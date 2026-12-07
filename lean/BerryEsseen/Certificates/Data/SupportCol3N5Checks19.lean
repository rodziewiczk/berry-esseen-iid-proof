module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 19)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl19_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl19_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl19_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip20_dbase :
    computeStripDBaseHi supCol3N5Strip20.rhoLo supCol3N5Strip20.rhoHi supCol3N5Strip20.R
      supCol3N5Strip20.bRhoHiHi supCol3N5Strip20.bRhoLoHi supCol3N5Strip20.sRhoLo = some ⟨false, 2493076058456374795⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip20_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip20 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S20G0_head :
    checkSupportHGroupHeader ⟨99, 80⟩ supCol3N5S20G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S20G0B0_bds :
    computeSubcellBounds ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ ⟨462449391, 500000000⟩ ⟨false, 2493076058456374795⟩
      ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N5S20G0B0 =
      some (⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩, ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩, ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩, ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S20G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S20G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 7101087005982538⟩, ⟨false, 148474443321640228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S20G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S20G0B0.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 23435456800393889⟩, ⟨false, 48028188437509888⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S20G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S20G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨331, 512⟩, [⟨false, 5826364079402182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S20G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c
      ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S20G0B0.highPanels =
      [some ⟨⟨331, 512⟩, ⟨1023, 1024⟩, [⟨false, 22081762688154158⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S20G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N5S20G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 7101087005982538⟩, ⟨false, 148474443321640228⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 23435456800393889⟩, ⟨false, 48028188437509888⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨331, 512⟩, [⟨false, 5826364079402182⟩]⟩,
      some ⟨⟨331, 512⟩, ⟨1023, 1024⟩, [⟨false, 22081762688154158⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S20G0B0_ok :
    checkSupportSubcellSpec [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ ⟨10101, 12500⟩ ⟨1, 1⟩ supCol3N5S20G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S20G0B0_bds supCol3N5Sl19_a0_eq supCol3N5Sl19_endN_eq supCol3N5Sl19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S20G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S20G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S20G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S20G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 157983494675616217⟩, ⟨false, 157983494675616217⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S20G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S20G0B0.highPanels)) (congrArg₂ List.append supCol3N5S20G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S20G0B0.highPanels)) (congrArg₂ List.append supCol3N5S20G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ supCol3N5S20G0B0.c ⟨⟨false, 2493076058456374795⟩, ⟨false, 2493076058456374795⟩⟩ ⟨⟨false, 2297660985632613106⟩, ⟨false, 2297660985632613106⟩⟩ ⟨⟨false, 21648294779991592⟩, ⟨false, 21648294779991592⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S20G0B0.highPanels))) = []))))))
    supCol3N5S20G0B0_fin

private theorem supCol3N5S20G0_ok :
    checkSupportHGroupSpec [5] ⟨197, 160⟩ ⟨99, 80⟩ ⟨13, 5⟩ ⟨462449391, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2493076058456374795⟩ supCol3N5S20G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S20G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S20G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S20G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip20_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip20 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip20_head supCol3N5Strip20_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S20G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S20G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip21_dbase :
    computeStripDBaseHi supCol3N5Strip21.rhoLo supCol3N5Strip21.rhoHi supCol3N5Strip21.R
      supCol3N5Strip21.bRhoHiHi supCol3N5Strip21.bRhoLoHi supCol3N5Strip21.sRhoLo = some ⟨false, 2498126160170751506⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip21_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip21 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S21G0_head :
    checkSupportHGroupHeader ⟨199, 160⟩ supCol3N5S21G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S21G0B0_bds :
    computeSubcellBounds ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ ⟨923029047, 1000000000⟩ ⟨false, 2498126160170751506⟩
      ⟨40201, 50000⟩ ⟨1, 1⟩ supCol3N5S21G0B0 =
      some (⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩, ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩, ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩, ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S21G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c
      ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S21G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 12490374382272953⟩, ⟨false, 168629264306985141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S21G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c
      ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S21G0B0.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 18637647694488237⟩, ⟨false, 27891328300598144⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S21G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c
      ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S21G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨83, 128⟩, [⟨false, 6087845967292544⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S21G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c
      ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S21G0B0.highPanels =
      [some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 22527734447130682⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S21G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ ⟨923029047, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨40201, 50000⟩ ⟨1, 1⟩ supCol3N5S21G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 12490374382272953⟩, ⟨false, 168629264306985141⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 18637647694488237⟩, ⟨false, 27891328300598144⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨83, 128⟩, [⟨false, 6087845967292544⟩]⟩,
      some ⟨⟨83, 128⟩, ⟨1023, 1024⟩, [⟨false, 22527734447130682⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S21G0B0_ok :
    checkSupportSubcellSpec [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ ⟨923029047, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2498126160170751506⟩ ⟨40201, 50000⟩ ⟨1, 1⟩ supCol3N5S21G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S21G0B0_bds supCol3N5Sl19_a0_eq supCol3N5Sl19_endN_eq supCol3N5Sl19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S21G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S21G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S21G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S21G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 160184123778771176⟩, ⟨false, 160184123778771176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S21G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S21G0B0.highPanels)) (congrArg₂ List.append supCol3N5S21G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S21G0B0.highPanels)) (congrArg₂ List.append supCol3N5S21G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ supCol3N5S21G0B0.c ⟨⟨false, 2498126160170751506⟩, ⟨false, 2498126160170751506⟩⟩ ⟨⟨false, 2327785708817501690⟩, ⟨false, 2327785708817501690⟩⟩ ⟨⟨false, 22255594512067445⟩, ⟨false, 22255594512067445⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S21G0B0.highPanels))) = []))))))
    supCol3N5S21G0B0_fin

private theorem supCol3N5S21G0_ok :
    checkSupportHGroupSpec [5] ⟨99, 80⟩ ⟨199, 160⟩ ⟨13, 5⟩ ⟨923029047, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2498126160170751506⟩ supCol3N5S21G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S21G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S21G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S21G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip21_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip21 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip21_head supCol3N5Strip21_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S21G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S21G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip22_dbase :
    computeStripDBaseHi supCol3N5Strip22.rhoLo supCol3N5Strip22.rhoHi supCol3N5Strip22.R
      supCol3N5Strip22.bRhoHiHi supCol3N5Strip22.bRhoLoHi supCol3N5Strip22.sRhoLo = some ⟨false, 2503182368910338118⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip22_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip22 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S22G0_head :
    checkSupportHGroupHeader ⟨5, 4⟩ supCol3N5S22G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S22G0B0_bds :
    computeSubcellBounds ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ ⟨921164609, 1000000000⟩ ⟨false, 2503182368910338118⟩
      ⟨4, 5⟩ ⟨1, 1⟩ supCol3N5S22G0B0 =
      some (⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩, ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩, ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩, ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S22G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S22G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨607, 2560⟩, [(⟨false, 16240937755312495⟩, ⟨false, 178783285930243311⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S22G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S22G0B0.lowPanels =
      [some ⟨⟨607, 2560⟩, ⟨37, 100⟩, [(⟨false, 15937231367336747⟩, ⟨false, 19667220218874743⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S22G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S22G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨335, 512⟩, [⟨false, 5894327981026761⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S22G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c
      ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S22G0B0.highPanels =
      [some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 21532710988871929⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S22G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N5S22G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨607, 2560⟩, [(⟨false, 16240937755312495⟩, ⟨false, 178783285930243311⟩)]⟩,
      some ⟨⟨607, 2560⟩, ⟨37, 100⟩, [(⟨false, 15937231367336747⟩, ⟨false, 19667220218874743⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨335, 512⟩, [⟨false, 5894327981026761⟩]⟩,
      some ⟨⟨335, 512⟩, ⟨1023, 1024⟩, [⟨false, 21532710988871929⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S22G0B0_ok :
    checkSupportSubcellSpec [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ ⟨4, 5⟩ ⟨1, 1⟩ supCol3N5S22G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S22G0B0_bds supCol3N5Sl19_a0_eq supCol3N5Sl19_endN_eq supCol3N5Sl19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S22G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S22G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S22G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S22G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 162361906118100166⟩, ⟨false, 162361906118100166⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S22G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S22G0B0.highPanels)) (congrArg₂ List.append supCol3N5S22G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S22G0B0.highPanels)) (congrArg₂ List.append supCol3N5S22G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ supCol3N5S22G0B0.c ⟨⟨false, 2503182368910338118⟩, ⟨false, 2503182368910338118⟩⟩ ⟨⟨false, 2357910432002390270⟩, ⟨false, 2357910432002390270⟩⟩ ⟨⟨false, 22864859795717108⟩, ⟨false, 22864859795717108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S22G0B0.highPanels))) = []))))))
    supCol3N5S22G0B0_fin

private theorem supCol3N5S22G0_ok :
    checkSupportHGroupSpec [5] ⟨199, 160⟩ ⟨5, 4⟩ ⟨13, 5⟩ ⟨921164609, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2503182368910338118⟩ supCol3N5S22G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S22G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S22G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S22G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip22_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip22 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip22_head supCol3N5Strip22_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S22G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S22G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip23_dbase :
    computeStripDBaseHi supCol3N5Strip23.rhoLo supCol3N5Strip23.rhoHi supCol3N5Strip23.R
      supCol3N5Strip23.bRhoHiHi supCol3N5Strip23.bRhoLoHi supCol3N5Strip23.sRhoLo = some ⟨false, 2510778100554299665⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip23_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip23 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S23G0_head :
    checkSupportHGroupHeader ⟨403, 320⟩ supCol3N5S23G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S23G0B0_bds :
    computeSubcellBounds ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ ⟨7174827, 7812500⟩ ⟨false, 2510778100554299665⟩
      ⟨19851, 25000⟩ ⟨1, 1⟩ supCol3N5S23G0B0 =
      some (⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩, ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩, ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩, ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S23G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c
      ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S23G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 13420626337293397⟩, ⟨false, 171420469560163508⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S23G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c
      ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S23G0B0.lowPanels =
      [some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 19285983357673979⟩, ⟨false, 27017950496336582⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S23G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c
      ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S23G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨167, 256⟩, [⟨false, 6132145676078860⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S23G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c
      ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S23G0B0.highPanels =
      [some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 22101347792944019⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S23G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ ⟨7174827, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨19851, 25000⟩ ⟨1, 1⟩ supCol3N5S23G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 13420626337293397⟩, ⟨false, 171420469560163508⟩)]⟩,
      some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 19285983357673979⟩, ⟨false, 27017950496336582⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨167, 256⟩, [⟨false, 6132145676078860⟩]⟩,
      some ⟨⟨167, 256⟩, ⟨1023, 1024⟩, [⟨false, 22101347792944019⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S23G0B0_ok :
    checkSupportSubcellSpec [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ ⟨7174827, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2510778100554299665⟩ ⟨19851, 25000⟩ ⟨1, 1⟩ supCol3N5S23G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S23G0B0_bds supCol3N5Sl19_a0_eq supCol3N5Sl19_endN_eq supCol3N5Sl19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S23G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S23G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S23G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S23G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 165587731405069678⟩, ⟨false, 165587731405069678⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S23G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S23G0B0.highPanels)) (congrArg₂ List.append supCol3N5S23G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S23G0B0.highPanels)) (congrArg₂ List.append supCol3N5S23G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ supCol3N5S23G0B0.c ⟨⟨false, 2510778100554299665⟩, ⟨false, 2510778100554299665⟩⟩ ⟨⟨false, 2497996812468101661⟩, ⟨false, 2497996812468101661⟩⟩ ⟨⟨false, 23782448919822725⟩, ⟨false, 23782448919822725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S23G0B0.highPanels))) = []))))))
    supCol3N5S23G0B0_fin

private theorem supCol3N5S23G0_ok :
    checkSupportHGroupSpec [5] ⟨5, 4⟩ ⟨403, 320⟩ ⟨117, 40⟩ ⟨7174827, 7812500⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2510778100554299665⟩ supCol3N5S23G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S23G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S23G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S23G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip23_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip23 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip23_head supCol3N5Strip23_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S23G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S23G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N5Strip24_dbase :
    computeStripDBaseHi supCol3N5Strip24.rhoLo supCol3N5Strip24.rhoHi supCol3N5Strip24.R
      supCol3N5Strip24.bRhoHiHi supCol3N5Strip24.bRhoLoHi supCol3N5Strip24.sRhoLo = some ⟨false, 2518387488553483278⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip24_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip24 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S24G0_head :
    checkSupportHGroupHeader ⟨203, 160⟩ supCol3N5S24G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S24G0B0_bds :
    computeSubcellBounds ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ ⟨228900737, 250000000⟩ ⟨false, 2518387488553483278⟩
      ⟨78817, 100000⟩ ⟨1, 1⟩ supCol3N5S24G0B0 =
      some (⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩, ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩, ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩, ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S24G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c
      ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S24G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 19099188441314807⟩, ⟨false, 182962675363320994⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S24G0B0_low1 :
    evalSupportLowChunk16 [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c
      ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S24G0B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 13454292926102183⟩, ⟨false, 14936961373218862⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S24G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c
      ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S24G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨339, 512⟩, [⟨false, 7566884963510161⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S24G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c
      ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S24G0B0.highPanels =
      [some ⟨⟨339, 512⟩, ⟨1023, 1024⟩, [⟨false, 22495841140442734⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S24G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ ⟨228900737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨78817, 100000⟩ ⟨1, 1⟩ supCol3N5S24G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 19099188441314807⟩, ⟨false, 182962675363320994⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 13454292926102183⟩, ⟨false, 14936961373218862⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨339, 512⟩, [⟨false, 7566884963510161⟩]⟩,
      some ⟨⟨339, 512⟩, ⟨1023, 1024⟩, [⟨false, 22495841140442734⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S24G0B0_ok :
    checkSupportSubcellSpec [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ ⟨228900737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2518387488553483278⟩ ⟨78817, 100000⟩ ⟨1, 1⟩ supCol3N5S24G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S24G0B0_bds supCol3N5Sl19_a0_eq supCol3N5Sl19_endN_eq supCol3N5Sl19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S24G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S24G0B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S24G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S24G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 168767061451489580⟩, ⟨false, 168767061451489580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S24G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S24G0B0.highPanels)) (congrArg₂ List.append supCol3N5S24G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S24G0B0.highPanels)) (congrArg₂ List.append supCol3N5S24G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ supCol3N5S24G0B0.c ⟨⟨false, 2518387488553483278⟩, ⟨false, 2518387488553483278⟩⟩ ⟨⟨false, 2546613992270315683⟩, ⟨false, 2546613992270315683⟩⟩ ⟨⟨false, 24704475471366543⟩, ⟨false, 24704475471366543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S24G0B0.highPanels))) = []))))))
    supCol3N5S24G0B0_fin

private theorem supCol3N5S24G0_ok :
    checkSupportHGroupSpec [5] ⟨403, 320⟩ ⟨203, 160⟩ ⟨117, 40⟩ ⟨228900737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2518387488553483278⟩ supCol3N5S24G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S24G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S24G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S24G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip24_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip24 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip24_head supCol3N5Strip24_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S24G0] at hgrp
  cases hgrp with
  | head => exact supCol3N5S24G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
