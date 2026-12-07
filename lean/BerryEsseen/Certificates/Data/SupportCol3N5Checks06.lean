module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 06)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl06_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl06_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl06_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip06_dbase :
    computeStripDBaseHi supCol3N5Strip06.rhoLo supCol3N5Strip06.rhoHi supCol3N5Strip06.R
      supCol3N5Strip06.bRhoHiHi supCol3N5Strip06.bRhoLoHi supCol3N5Strip06.sRhoLo = some ⟨false, 2466037015836865613⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip06_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip06 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G0_head :
    checkSupportHGroupHeader ⟨1541, 1280⟩ supCol3N5S06G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G0B0_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨41531, 50000⟩ ⟨91531, 100000⟩ supCol3N5S06G0B0 =
      some (⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩, ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩, ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩, ⟨⟨false, 134059754063057122⟩, ⟨false, 134059754063057122⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c
      ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 134059754063057122⟩, ⟨false, 134059754063057122⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29452104424036775⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c
      ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7919054442254702⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c
      ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20919047235842934⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41531, 50000⟩ ⟨91531, 100000⟩ supCol3N5S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29452104424036775⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7919054442254702⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20919047235842934⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G0B0_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨41531, 50000⟩ ⟨91531, 100000⟩ supCol3N5S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G0B0_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 134059754063057122⟩, ⟨false, 134059754063057122⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 134059754063057122⟩, ⟨false, 134059754063057122⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S06G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G0B0.highPanels)) (congrArg₂ List.append supCol3N5S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G0B0.highPanels)) (congrArg₂ List.append supCol3N5S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G0B0.c ⟨⟨false, 2443289987537279974⟩, ⟨false, 2443289987537279974⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 15588240472256543⟩, ⟨false, 15588240472256543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G0B0.highPanels))) = []))))))
    supCol3N5S06G0B0_fin

private theorem supCol3N5S06G0_ok :
    checkSupportHGroupSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ supCol3N5S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S06G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S06G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S06G1_head :
    checkSupportHGroupHeader ⟨1541, 1280⟩ supCol3N5S06G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B0_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B0 =
      some (⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩, ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩, ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩, ⟨⟨false, 118550998654316598⟩, ⟨false, 118550998654316598⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c
      ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 118550998654316598⟩, ⟨false, 118550998654316598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28353362569738619⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c
      ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17442359546082207⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c
      ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11470650694198908⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28353362569738619⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17442359546082207⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11470650694198908⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B0_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G1B0_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 118550998654316598⟩, ⟨false, 118550998654316598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 118550998654316598⟩, ⟨false, 118550998654316598⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S06G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B0.highPanels)) (congrArg₂ List.append supCol3N5S06G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B0.highPanels)) (congrArg₂ List.append supCol3N5S06G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B0.c ⟨⟨false, 2446644474977816490⟩, ⟨false, 2446644474977816490⟩⟩ ⟨⟨false, 2134425980105605931⟩, ⟨false, 2134425980105605931⟩⟩ ⟨⟨false, 12190196145858506⟩, ⟨false, 12190196145858506⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B0.highPanels))) = []))))))
    supCol3N5S06G1B0_fin

private theorem supCol3N5S06G1B1_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B1 =
      some (⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩, ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩, ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩, ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c
      ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23954351819231552⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c
      ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4037787310314487⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c
      ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10555723601794861⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c
      ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18361073986076362⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23954351819231552⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4037787310314487⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10555723601794861⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18361073986076362⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B1_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G1B1_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 131278921016529588⟩, ⟨false, 131278921016529588⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B1.highPanels)) (congrArg₂ List.append supCol3N5S06G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B1.highPanels)) (congrArg₂ List.append supCol3N5S06G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B1.c ⟨⟨false, 2463905121397619791⟩, ⟨false, 2463905121397619791⟩⟩ ⟨⟨false, 2088460830214465968⟩, ⟨false, 2088460830214465968⟩⟩ ⟨⟨false, 14948246723128963⟩, ⟨false, 14948246723128963⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B1.highPanels))) = []))))))
    supCol3N5S06G1B1_fin

private theorem supCol3N5S06G1B2_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B2 =
      some (⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩, ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩, ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩, ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16995351350893749⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11251041612691258⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7658930139812941⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B2.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21127460411966920⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16995351350893749⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11251041612691258⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7658930139812941⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21127460411966920⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B2_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G1B2_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 138670176609670145⟩, ⟨false, 138670176609670145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B2.highPanels)) (congrArg₂ List.append supCol3N5S06G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B2.highPanels)) (congrArg₂ List.append supCol3N5S06G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B2.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2004380238671523887⟩, ⟨false, 2004380238671523887⟩⟩ ⟨⟨false, 16678861313732242⟩, ⟨false, 16678861313732242⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B2.highPanels))) = []))))))
    supCol3N5S06G1B2_fin

private theorem supCol3N5S06G1B3_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B3 =
      some (⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩, ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩, ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩, ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14616019168215287⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14039695939802634⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨41, 64⟩, [⟨false, 4595852419341065⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B3.highPanels =
      [some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 23886737209541497⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14616019168215287⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14039695939802634⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨41, 64⟩, [⟨false, 4595852419341065⟩]⟩,
      some ⟨⟨41, 64⟩, ⟨1023, 1024⟩, [⟨false, 23886737209541497⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B3_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G1B3_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 142540000073336104⟩, ⟨false, 142540000073336104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B3.highPanels)) (congrArg₂ List.append supCol3N5S06G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B3.highPanels)) (congrArg₂ List.append supCol3N5S06G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B3.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1924985737402825155⟩, ⟨false, 1924985737402825155⟩⟩ ⟨⟨false, 17622753621752502⟩, ⟨false, 17622753621752502⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G1B3.highPanels))) = []))))))
    supCol3N5S06G1B3_fin

private theorem supCol3N5S06G1B4_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B4 =
      some (⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩, ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩, ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩, ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4904408951527196⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20274798820447089⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S06G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3776343317564284⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3697636085526231⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G1B4.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6114836388550805⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S06G1B4.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18426895022400533⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4904408951527196⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20274798820447089⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3776343317564284⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3697636085526231⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6114836388550805⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18426895022400533⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G1B4_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨91531, 100000⟩ ⟨374593, 400000⟩ supCol3N5S06G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G1B4_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S06G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S06G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 145719153577365870⟩, ⟨false, 145719153577365870⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S06G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G1B4.highPanels)) (congrArg₂ List.append supCol3N5S06G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G1B4.highPanels)) (congrArg₂ List.append supCol3N5S06G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S06G1B4.highPanels)) (congrArg₂ List.append supCol3N5S06G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G1B4.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 1889840672528609406⟩, ⟨false, 1889840672528609406⟩⟩ ⟨⟨false, 18417621351025874⟩, ⟨false, 18417621351025874⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S06G1B4.highPanels))) = []))))))))
    supCol3N5S06G1B4_fin

private theorem supCol3N5S06G1_ok :
    checkSupportHGroupSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ supCol3N5S06G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S06G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S06G1B0, supCol3N5S06G1B1, supCol3N5S06G1B2, supCol3N5S06G1B3, supCol3N5S06G1B4] at hsc
  cases hsc with
  | head => exact supCol3N5S06G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S06G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S06G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S06G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S06G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S06G2_head :
    checkSupportHGroupHeader ⟨1541, 1280⟩ supCol3N5S06G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G2B0_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨374593, 400000⟩ ⟨191531, 200000⟩ supCol3N5S06G2B0 =
      some (⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩, ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩, ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩, ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4893177836468212⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G2B0.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20232631229508926⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S06G2B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3794632700399574⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3801331978680471⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G2B0.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨6029, 7168⟩, [⟨false, 13365643226861804⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_high2 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S06G2B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11103602954718124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨374593, 400000⟩ ⟨191531, 200000⟩ supCol3N5S06G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4893177836468212⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20232631229508926⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3794632700399574⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3801331978680471⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨6029, 7168⟩, [⟨false, 13365643226861804⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11103602954718124⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G2B0_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨374593, 400000⟩ ⟨191531, 200000⟩ supCol3N5S06G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G2B0_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S06G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 145376700072001318⟩, ⟨false, 145376700072001318⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S06G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G2B0.highPanels)) (congrArg₂ List.append supCol3N5S06G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G2B0.highPanels)) (congrArg₂ List.append supCol3N5S06G2B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S06G2B0.highPanels)) (congrArg₂ List.append supCol3N5S06G2B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G2B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 18331156838844443⟩, ⟨false, 18331156838844443⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S06G2B0.highPanels))) = []))))))))
    supCol3N5S06G2B0_fin

private theorem supCol3N5S06G2_ok :
    checkSupportHGroupSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ supCol3N5S06G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S06G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S06G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S06G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S06G3_head :
    checkSupportHGroupHeader ⟨1541, 1280⟩ supCol3N5S06G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G3B0_bds :
    computeSubcellBounds ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩ ⟨false, 2466037015836865613⟩
      ⟨191531, 200000⟩ ⟨1, 1⟩ supCol3N5S06G3B0 =
      some (⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩, ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩, ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩, ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17168745143634485⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G3B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11249324084043485⟩, ⟨false, 13179610427941208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S06G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7424171814223710⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c
      ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S06G3B0.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21228979659702855⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S06G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨191531, 200000⟩ ⟨1, 1⟩ supCol3N5S06G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17168745143634485⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11249324084043485⟩, ⟨false, 13179610427941208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7424171814223710⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21228979659702855⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S06G3B0_ok :
    checkSupportSubcellSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ ⟨191531, 200000⟩ ⟨1, 1⟩ supCol3N5S06G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S06G3B0_bds supCol3N5Sl06_a0_eq supCol3N5Sl06_endN_eq supCol3N5Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S06G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 140191436035320224⟩, ⟨false, 140191436035320224⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S06G3B0.highPanels)) (congrArg₂ List.append supCol3N5S06G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S06G3B0.highPanels)) (congrArg₂ List.append supCol3N5S06G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ supCol3N5S06G3B0.c ⟨⟨false, 2466037015836865613⟩, ⟨false, 2466037015836865613⟩⟩ ⟨⟨false, 2135740598513836979⟩, ⟨false, 2135740598513836979⟩⟩ ⟨⟨false, 17046814253280225⟩, ⟨false, 17046814253280225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S06G3B0.highPanels))) = []))))))
    supCol3N5S06G3B0_fin

private theorem supCol3N5S06G3_ok :
    checkSupportHGroupSpec [5] ⟨77, 64⟩ ⟨1541, 1280⟩ ⟨13, 5⟩ ⟨935039901, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2466037015836865613⟩ supCol3N5S06G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S06G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S06G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S06G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip06_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip06_head supCol3N5Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S06G0, supCol3N5S06G1, supCol3N5S06G2, supCol3N5S06G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S06G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S06G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S06G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S06G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
