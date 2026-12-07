module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 05)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl05_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl05_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl05_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip05_dbase :
    computeStripDBaseHi supCol3N5Strip05.rhoLo supCol3N5Strip05.rhoHi supCol3N5Strip05.R
      supCol3N5Strip05.bRhoHiHi supCol3N5Strip05.bRhoLoHi supCol3N5Strip05.sRhoLo = some ⟨false, 2465410324600449478⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip05_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip05 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G0_head :
    checkSupportHGroupHeader ⟨77, 64⟩ supCol3N5S05G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G0B0_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨20779, 25000⟩ ⟨45779, 50000⟩ supCol3N5S05G0B0 =
      some (⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩, ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩, ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩, ⟨⟨false, 133763468129352353⟩, ⟨false, 133763468129352353⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c
      ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 133763468129352353⟩, ⟨false, 133763468129352353⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29394744780804049⟩, ⟨false, 191455487039586964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c
      ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7933263797381723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c
      ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G0B0.highPanels =
      [some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20879946337298592⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨20779, 25000⟩ ⟨45779, 50000⟩ supCol3N5S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 29394744780804049⟩, ⟨false, 191455487039586964⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨367, 512⟩, [⟨false, 7933263797381723⟩]⟩,
      some ⟨⟨367, 512⟩, ⟨1023, 1024⟩, [⟨false, 20879946337298592⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G0B0_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨20779, 25000⟩ ⟨45779, 50000⟩ supCol3N5S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G0B0_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 133763468129352353⟩, ⟨false, 133763468129352353⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 133763468129352353⟩, ⟨false, 133763468129352353⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G0B0.highPanels)) (congrArg₂ List.append supCol3N5S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G0B0.highPanels)) (congrArg₂ List.append supCol3N5S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G0B0.c ⟨⟨false, 2442700556418049723⟩, ⟨false, 2442700556418049723⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 15519413363786433⟩, ⟨false, 15519413363786433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G0B0.highPanels))) = []))))))
    supCol3N5S05G0B0_fin

private theorem supCol3N5S05G0_ok :
    checkSupportHGroupSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ supCol3N5S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S05G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S05G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S05G1_head :
    checkSupportHGroupHeader ⟨77, 64⟩ supCol3N5S05G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B0_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B0 =
      some (⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩, ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩, ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩, ⟨⟨false, 118287528623971942⟩, ⟨false, 118287528623971942⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c
      ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 118287528623971942⟩, ⟨false, 118287528623971942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28299809424188868⟩, ⟨false, 192020466466163018⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c
      ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17364072554915400⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c
      ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B0.highPanels =
      [some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11457785431412337⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28299809424188868⟩, ⟨false, 192020466466163018⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6005, 7168⟩, [⟨false, 17364072554915400⟩]⟩,
      some ⟨⟨6005, 7168⟩, ⟨1023, 1024⟩, [⟨false, 11457785431412337⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B0_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G1B0_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 118287528623971942⟩, ⟨false, 118287528623971942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 118287528623971942⟩, ⟨false, 118287528623971942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S05G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B0.highPanels)) (congrArg₂ List.append supCol3N5S05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B0.highPanels)) (congrArg₂ List.append supCol3N5S05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B0.c ⟨⟨false, 2446063994199902326⟩, ⟨false, 2446063994199902326⟩⟩ ⟨⟨false, 2130776267628431468⟩, ⟨false, 2130776267628431468⟩⟩ ⟨⟨false, 12136072900069910⟩, ⟨false, 12136072900069910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B0.highPanels))) = []))))))
    supCol3N5S05G1B0_fin

private theorem supCol3N5S05G1B1_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B1 =
      some (⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩, ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩, ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩, ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c
      ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23908937064789247⟩, ⟨false, 189555593680121501⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c
      ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B1.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4029615606265352⟩, ⟨false, 3111053952669726⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c
      ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10507208225982956⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c
      ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B1.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18329154626776143⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 23908937064789247⟩, ⟨false, 189555593680121501⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4029615606265352⟩, ⟨false, 3111053952669726⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨5463, 7168⟩, [⟨false, 10507208225982956⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18329154626776143⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B1_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G1B1_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 130991500725831056⟩, ⟨false, 130991500725831056⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B1.highPanels)) (congrArg₂ List.append supCol3N5S05G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B1.highPanels)) (congrArg₂ List.append supCol3N5S05G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B1.c ⟨⟨false, 2463259335094949719⟩, ⟨false, 2463259335094949719⟩⟩ ⟨⟨false, 2084856435000755080⟩, ⟨false, 2084856435000755080⟩⟩ ⟨⟨false, 14882863398628895⟩, ⟨false, 14882863398628895⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B1.highPanels))) = []))))))
    supCol3N5S05G1B1_fin

private theorem supCol3N5S05G1B2_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B2 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩, ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩, ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16962199635149125⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B2.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11427380589269234⟩, ⟨false, 13182634654383478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7382434492408097⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B2.highPanels =
      [some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21188377466985030⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16962199635149125⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11427380589269234⟩, ⟨false, 13182634654383478⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨23, 32⟩, [⟨false, 7382434492408097⟩]⟩,
      some ⟨⟨23, 32⟩, ⟨1023, 1024⟩, [⟨false, 21188377466985030⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B2_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G1B2_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 138369724167192207⟩, ⟨false, 138369724167192207⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B2.highPanels)) (congrArg₂ List.append supCol3N5S05G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B2.highPanels)) (congrArg₂ List.append supCol3N5S05G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2000974137014938278⟩, ⟨false, 2000974137014938278⟩⟩ ⟨⟨false, 16606664451656503⟩, ⟨false, 16606664451656503⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B2.highPanels))) = []))))))
    supCol3N5S05G1B2_fin

private theorem supCol3N5S05G1B3_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B3 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩, ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩, ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14587207363317574⟩, ⟨false, 173746568465170902⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B3.lowPanels =
      [some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14013638883667794⟩, ⟨false, 18774509989465148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4491722413871788⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B3.highPanels =
      [some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23869220204615437⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨591, 2560⟩, [(⟨false, 14587207363317574⟩, ⟨false, 173746568465170902⟩)]⟩,
      some ⟨⟨591, 2560⟩, ⟨9, 25⟩, [(⟨false, 14013638883667794⟩, ⟨false, 18774509989465148⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨327, 512⟩, [⟨false, 4491722413871788⟩]⟩,
      some ⟨⟨327, 512⟩, ⟨1023, 1024⟩, [⟨false, 23869220204615437⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B3_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G1B3_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 142233022960906490⟩, ⟨false, 142233022960906490⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B3.highPanels)) (congrArg₂ List.append supCol3N5S05G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B3.highPanels)) (congrArg₂ List.append supCol3N5S05G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1921859580076129159⟩, ⟨false, 1921859580076129159⟩⟩ ⟨⟨false, 17546929899183710⟩, ⟨false, 17546929899183710⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G1B3.highPanels))) = []))))))
    supCol3N5S05G1B3_fin

private theorem supCol3N5S05G1B4_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B4 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩, ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩, ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4894877656499751⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20239234994900175⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3769012972926111⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3681011632641939⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G1B4.highPanels =
      [some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6087443918916102⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G1B4.highPanels =
      [some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18364738999266321⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4894877656499751⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20239234994900175⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3769012972926111⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨102, 175⟩, [⟨false, 3681011632641939⟩]⟩,
      some ⟨⟨102, 175⟩, ⟨5463, 7168⟩, [⟨false, 6087443918916102⟩]⟩,
      some ⟨⟨5463, 7168⟩, ⟨1023, 1024⟩, [⟨false, 18364738999266321⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G1B4_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨45779, 50000⟩ ⟨187337, 200000⟩ supCol3N5S05G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G1B4_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 145424291267011233⟩, ⟨false, 145424291267011233⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G1B4.highPanels)) (congrArg₂ List.append supCol3N5S05G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G1B4.highPanels)) (congrArg₂ List.append supCol3N5S05G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G1B4.highPanels)) (congrArg₂ List.append supCol3N5S05G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G1B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1886870437632300454⟩, ⟨false, 1886870437632300454⟩⟩ ⟨⟨false, 18343160749459859⟩, ⟨false, 18343160749459859⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G1B4.highPanels))) = []))))))))
    supCol3N5S05G1B4_fin

private theorem supCol3N5S05G1_ok :
    checkSupportHGroupSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ supCol3N5S05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S05G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S05G1B0, supCol3N5S05G1B1, supCol3N5S05G1B2, supCol3N5S05G1B3, supCol3N5S05G1B4] at hsc
  cases hsc with
  | head => exact supCol3N5S05G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S05G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S05G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S05G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S05G1B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S05G2_head :
    checkSupportHGroupHeader ⟨77, 64⟩ supCol3N5S05G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B0_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B0 =
      some (⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩, ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩, ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩, ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c
      ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 23852440513964459⟩, ⟨false, 190372818616892982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c
      ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3781750783603307⟩, ⟨false, 2772318960186137⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c
      ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18317171860363196⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c
      ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B0.highPanels =
      [some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10984517284827423⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 23852440513964459⟩, ⟨false, 190372818616892982⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 3781750783603307⟩, ⟨false, 2772318960186137⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6029, 7168⟩, [⟨false, 18317171860363196⟩]⟩,
      some ⟨⟨6029, 7168⟩, ⟨1023, 1024⟩, [⟨false, 10984517284827423⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B0_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G2B0_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 125009005693068927⟩, ⟨false, 125009005693068927⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B0.highPanels)) (congrArg₂ List.append supCol3N5S05G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B0.highPanels)) (congrArg₂ List.append supCol3N5S05G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B0.c ⟨⟨false, 2458462206170569506⟩, ⟨false, 2458462206170569506⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 13554480024812031⟩, ⟨false, 13554480024812031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B0.highPanels))) = []))))))
    supCol3N5S05G2B0_fin

private theorem supCol3N5S05G2B1_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B1 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩, ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩, ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B1_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16718478391974560⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B1_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B1.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11448997109596919⟩, ⟨false, 13209909593652260⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B1_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B1.highPanels =
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7615532769910663⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B1_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B1.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21087264072544030⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 16718478391974560⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11448997109596919⟩, ⟨false, 13209909593652260⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨369, 512⟩, [⟨false, 7615532769910663⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 21087264072544030⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B1_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G2B1_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B1.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 136228935985755651⟩, ⟨false, 136228935985755651⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B1.highPanels)) (congrArg₂ List.append supCol3N5S05G2B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B1.highPanels)) (congrArg₂ List.append supCol3N5S05G2B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B1.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16096779291266328⟩, ⟨false, 16096779291266328⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B1.highPanels))) = []))))))
    supCol3N5S05G2B1_fin

private theorem supCol3N5S05G2B2_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B2 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩, ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩, ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B2_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11878737123274967⟩, ⟨false, 166667324362224020⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B2_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B2.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16781552158653132⟩, ⟨false, 25843660317410591⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B2_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B2.highPanels =
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4133013895559361⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B2_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B2.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24200988738301443⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11878737123274967⟩, ⟨false, 166667324362224020⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 16781552158653132⟩, ⟨false, 25843660317410591⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨31, 50⟩, [⟨false, 4133013895559361⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 24200988738301443⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B2_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G2B2_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B2.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 142829022666535795⟩, ⟨false, 142829022666535795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B2.highPanels)) (congrArg₂ List.append supCol3N5S05G2B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B2.highPanels)) (congrArg₂ List.append supCol3N5S05G2B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B2.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2071377440753162350⟩, ⟨false, 2071377440753162350⟩⟩ ⟨⟨false, 17694291965552642⟩, ⟨false, 17694291965552642⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G2B2.highPanels))) = []))))))
    supCol3N5S05G2B2_fin

private theorem supCol3N5S05G2B3_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B3 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩, ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩, ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4883896808882523⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20197393132965443⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_low2 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G2B3.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3778700101527658⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3784214770274370⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B3.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9359486877154498⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_high2 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G2B3.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15035636478917243⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4883896808882523⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20197393132965443⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3778700101527658⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3784214770274370⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9359486877154498⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15035636478917243⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B3_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G2B3_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G2B3.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G2B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B3.highPanels)) (congrArg₂ List.append supCol3N5S05G2B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B3.highPanels)) (congrArg₂ List.append supCol3N5S05G2B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G2B3.highPanels)) (congrArg₂ List.append supCol3N5S05G2B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B3.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2003778264256713755⟩, ⟨false, 2003778264256713755⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G2B3.highPanels))) = []))))))))
    supCol3N5S05G2B3_fin

private theorem supCol3N5S05G2B4_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B4 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩, ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩, ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4883896804867468⟩, ⟨false, 134588503358968775⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20197393132965443⟩, ⟨false, 54813025767423937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_low2 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G2B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3773807330432639⟩, ⟨false, 3080676704780205⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G2B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3784214770274370⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G2B4.highPanels =
      [some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9359486877154498⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_high2 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S05G2B4.highPanels =
      [some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15035636478917243⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G2B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4883896804867468⟩, ⟨false, 134588503358968775⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20197393132965443⟩, ⟨false, 54813025767423937⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 3773807330432639⟩, ⟨false, 3080676704780205⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨829, 1400⟩, [⟨false, 3784214770274370⟩]⟩,
      some ⟨⟨829, 1400⟩, ⟨2873, 3584⟩, [⟨false, 9359486877154498⟩]⟩,
      some ⟨⟨2873, 3584⟩, ⟨1023, 1024⟩, [⟨false, 15035636478917243⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G2B4_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨187337, 200000⟩ ⟨95779, 100000⟩ supCol3N5S05G2B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G2B4_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G2B4.lowPanels)) (congrArg₂ List.append supCol3N5S05G2B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 145089441293510510⟩, ⟨false, 145089441293510510⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G2B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G2B4.highPanels)) (congrArg₂ List.append supCol3N5S05G2B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G2B4.highPanels)) (congrArg₂ List.append supCol3N5S05G2B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S05G2B4.highPanels)) (congrArg₂ List.append supCol3N5S05G2B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G2B4.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 1973862988007311881⟩, ⟨false, 1973862988007311881⟩⟩ ⟨⟨false, 18258785087057188⟩, ⟨false, 18258785087057188⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S05G2B4.highPanels))) = []))))))))
    supCol3N5S05G2B4_fin

private theorem supCol3N5S05G2_ok :
    checkSupportHGroupSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ supCol3N5S05G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S05G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S05G2B0, supCol3N5S05G2B1, supCol3N5S05G2B2, supCol3N5S05G2B3, supCol3N5S05G2B4] at hsc
  cases hsc with
  | head => exact supCol3N5S05G2B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S05G2B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S05G2B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S05G2B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S05G2B4_ok
          | tail _ hsc =>
            nomatch hsc

private theorem supCol3N5S05G3_head :
    checkSupportHGroupHeader ⟨77, 64⟩ supCol3N5S05G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G3B0_bds :
    computeSubcellBounds ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩ ⟨false, 2465410324600449478⟩
      ⟨95779, 100000⟩ ⟨1, 1⟩ supCol3N5S05G3B0 =
      some (⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩, ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩, ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩, ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17137657513894986⟩, ⟨false, 179352462498987172⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G3B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11348150869070101⟩, ⟨false, 13180999758500999⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S05G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5691123615298387⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c
      ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S05G3B0.highPanels =
      [some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22798082663825668⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S05G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨95779, 100000⟩ ⟨1, 1⟩ supCol3N5S05G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 17137657513894986⟩, ⟨false, 179352462498987172⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 11348150869070101⟩, ⟨false, 13180999758500999⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨697, 1024⟩, [⟨false, 5691123615298387⟩]⟩,
      some ⟨⟨697, 1024⟩, ⟨1023, 1024⟩, [⟨false, 22798082663825668⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S05G3B0_ok :
    checkSupportSubcellSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ ⟨95779, 100000⟩ ⟨1, 1⟩ supCol3N5S05G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S05G3B0_bds supCol3N5Sl05_a0_eq supCol3N5Sl05_endN_eq supCol3N5Sl05_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S05G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 139909461981936132⟩, ⟨false, 139909461981936132⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S05G3B0.highPanels)) (congrArg₂ List.append supCol3N5S05G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S05G3B0.highPanels)) (congrArg₂ List.append supCol3N5S05G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ supCol3N5S05G3B0.c ⟨⟨false, 2465410324600449478⟩, ⟨false, 2465410324600449478⟩⟩ ⟨⟨false, 2131975008115725902⟩, ⟨false, 2131975008115725902⟩⟩ ⟨⟨false, 16978308994895455⟩, ⟨false, 16978308994895455⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S05G3B0.highPanels))) = []))))))
    supCol3N5S05G3B0_fin

private theorem supCol3N5S05G3_ok :
    checkSupportHGroupSpec [5] ⟨1539, 1280⟩ ⟨77, 64⟩ ⟨13, 5⟩ ⟨935277583, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2465410324600449478⟩ supCol3N5S05G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S05G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S05G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S05G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip05_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip05_head supCol3N5Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S05G0, supCol3N5S05G1, supCol3N5S05G2, supCol3N5S05G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S05G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S05G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S05G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
