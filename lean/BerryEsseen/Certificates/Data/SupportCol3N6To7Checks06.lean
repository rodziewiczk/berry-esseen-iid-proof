module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 06)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl06_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl06_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl06_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip20_dbase :
    computeStripDBaseHi supCol3N6To7Strip20.rhoLo supCol3N6To7Strip20.rhoHi supCol3N6To7Strip20.R
      supCol3N6To7Strip20.bRhoHiHi supCol3N6To7Strip20.bRhoLoHi supCol3N6To7Strip20.sRhoLo = some ⟨false, 2676095195799705905⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip20_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip20 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S20G0_head :
    checkSupportHGroupHeader ⟨29, 20⟩ supCol3N6To7S20G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S20G0B0_bds :
    computeSubcellBounds ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩ ⟨false, 2676095195799705905⟩
      ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N6To7S20G0B0 =
      some (⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩, ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩, ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩, ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S20G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S20G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 43329810947801554⟩, ⟨false, 195466340173587272⟩), (⟨false, 42445130585637788⟩, ⟨false, 183705583629876495⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S20G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S20G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨2371, 3072⟩, [⟨false, 15524578050312529⟩, ⟨false, 10419775237479701⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S20G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c
      ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S20G0B0.highPanels =
      [some ⟨⟨2371, 3072⟩, ⟨1023, 1024⟩, [⟨false, 15356027399610572⟩, ⟨false, 13896361736571889⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S20G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N6To7S20G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 43329810947801554⟩, ⟨false, 195466340173587272⟩), (⟨false, 42445130585637788⟩, ⟨false, 183705583629876495⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨2371, 3072⟩, [⟨false, 15524578050312529⟩, ⟨false, 10419775237479701⟩]⟩,
      some ⟨⟨2371, 3072⟩, ⟨1023, 1024⟩, [⟨false, 15356027399610572⟩, ⟨false, 13896361736571889⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S20G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2676095195799705905⟩ ⟨13793, 20000⟩ ⟨1, 1⟩ supCol3N6To7S20G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S20G0B0_bds supCol3N6To7Sl06_a0_eq supCol3N6To7Sl06_endN_eq supCol3N6To7Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S20G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S20G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 223726620952714567⟩, ⟨false, 223726620952714567⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S20G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S20G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S20G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S20G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S20G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ supCol3N6To7S20G0B0.c ⟨⟨false, 2676095195799705905⟩, ⟨false, 2676095195799705905⟩⟩ ⟨⟨false, 3626405532598509496⟩, ⟨false, 3626405532598509496⟩⟩ ⟨⟨false, 43414578289081522⟩, ⟨false, 43414578289081522⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S20G0B0.highPanels))) = []))))))
    supCol3N6To7S20G0B0_fin

private theorem supCol3N6To7S20G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨57, 40⟩ ⟨29, 20⟩ ⟨16, 5⟩ ⟨864221507, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2676095195799705905⟩ supCol3N6To7S20G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S20G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S20G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S20G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip20_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip20 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip20_head supCol3N6To7Strip20_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S20G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S20G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip21_dbase :
    computeStripDBaseHi supCol3N6To7Strip21.rhoLo supCol3N6To7Strip21.rhoHi supCol3N6To7Strip21.R
      supCol3N6To7Strip21.bRhoHiHi supCol3N6To7Strip21.bRhoLoHi supCol3N6To7Strip21.sRhoLo = some ⟨false, 2725803675064881383⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip21_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip21 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S21G0_head :
    checkSupportHGroupHeader ⟨3, 2⟩ supCol3N6To7S21G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S21G0B0_bds :
    computeSubcellBounds ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩ ⟨false, 2725803675064881383⟩
      ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N6To7S21G0B0 =
      some (⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩, ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩, ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩, ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S21G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S21G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 32654994621058180⟩, ⟨false, 190470572342149577⟩), (⟨false, 33198248825675259⟩, ⟨false, 180491172539024596⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S21G0B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S21G0B0.lowPanels =
      [some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 10355880665526130⟩, ⟨false, 6250601032967584⟩), (⟨false, 8627628897240931⟩, ⟨false, 4404266800162919⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S21G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S21G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨3051, 4096⟩, [⟨false, 16202988386124328⟩, ⟨false, 10764858036898854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S21G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c
      ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S21G0B0.highPanels =
      [some ⟨⟨3051, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18457955871975211⟩, ⟨false, 16647006324730313⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S21G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N6To7S21G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7563, 25600⟩, [(⟨false, 32654994621058180⟩, ⟨false, 190470572342149577⟩), (⟨false, 33198248825675259⟩, ⟨false, 180491172539024596⟩)]⟩,
      some ⟨⟨7563, 25600⟩, ⟨9, 25⟩, [(⟨false, 10355880665526130⟩, ⟨false, 6250601032967584⟩), (⟨false, 8627628897240931⟩, ⟨false, 4404266800162919⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨3051, 4096⟩, [⟨false, 16202988386124328⟩, ⟨false, 10764858036898854⟩]⟩,
      some ⟨⟨3051, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18457955871975211⟩, ⟨false, 16647006324730313⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S21G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2725803675064881383⟩ ⟨33333, 50000⟩ ⟨1, 1⟩ supCol3N6To7S21G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S21G0B0_bds supCol3N6To7Sl06_a0_eq supCol3N6To7Sl06_endN_eq supCol3N6To7Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S21G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S21G0B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S21G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S21G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 237383304859118928⟩, ⟨false, 237383304859118928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S21G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S21G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S21G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S21G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S21G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ supCol3N6To7S21G0B0.c ⟨⟨false, 2725803675064881383⟩, ⟨false, 2725803675064881383⟩⟩ ⟨⟨false, 3901237091264249772⟩, ⟨false, 3901237091264249772⟩⟩ ⟨⟨false, 48876556817329348⟩, ⟨false, 48876556817329348⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S21G0B0.highPanels))) = []))))))
    supCol3N6To7S21G0B0_fin

private theorem supCol3N6To7S21G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨29, 20⟩ ⟨3, 2⟩ ⟨16, 5⟩ ⟨850781059, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2725803675064881383⟩ supCol3N6To7S21G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S21G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S21G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S21G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip21_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip21 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip21_head supCol3N6To7Strip21_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S21G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S21G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip22_dbase :
    computeStripDBaseHi supCol3N6To7Strip22.rhoLo supCol3N6To7Strip22.rhoHi supCol3N6To7Strip22.R
      supCol3N6To7Strip22.bRhoHiHi supCol3N6To7Strip22.bRhoLoHi supCol3N6To7Strip22.sRhoLo = some ⟨false, 2771250297792762953⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip22_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip22 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S22G0_head :
    checkSupportHGroupHeader ⟨31, 20⟩ supCol3N6To7S22G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S22G0B0_bds :
    computeSubcellBounds ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ ⟨418822671, 500000000⟩ ⟨false, 2771250297792762953⟩
      ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N6To7S22G0B0 =
      some (⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩, ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩, ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩, ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S22G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c
      ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S22G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 47173180956043880⟩, ⟨false, 196844016587415297⟩), (⟨false, 46077848916816331⟩, ⟨false, 185047183420657430⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S22G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c
      ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S22G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1663, 2304⟩, [⟨false, 17584215807871218⟩, ⟨false, 11885425781049197⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S22G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c
      ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S22G0B0.highPanels =
      [some ⟨⟨1663, 2304⟩, ⟨1023, 1024⟩, [⟨false, 22283922469525432⟩, ⟨false, 20172608538026009⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S22G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N6To7S22G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 47173180956043880⟩, ⟨false, 196844016587415297⟩), (⟨false, 46077848916816331⟩, ⟨false, 185047183420657430⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1663, 2304⟩, [⟨false, 17584215807871218⟩, ⟨false, 11885425781049197⟩]⟩,
      some ⟨⟨1663, 2304⟩, ⟨1023, 1024⟩, [⟨false, 22283922469525432⟩, ⟨false, 20172608538026009⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S22G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2771250297792762953⟩ ⟨16129, 25000⟩ ⟨1, 1⟩ supCol3N6To7S22G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S22G0B0_bds supCol3N6To7Sl06_a0_eq supCol3N6To7Sl06_endN_eq supCol3N6To7Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S22G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S22G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 250600268809047447⟩, ⟨false, 250600268809047447⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S22G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S22G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S22G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S22G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S22G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ supCol3N6To7S22G0B0.c ⟨⟨false, 2771250297792762953⟩, ⟨false, 2771250297792762953⟩⟩ ⟨⟨false, 4300692833082156371⟩, ⟨false, 4300692833082156371⟩⟩ ⟨⟨false, 54470746253087002⟩, ⟨false, 54470746253087002⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S22G0B0.highPanels))) = []))))))
    supCol3N6To7S22G0B0_fin

private theorem supCol3N6To7S22G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨3, 2⟩ ⟨31, 20⟩ ⟨17, 5⟩ ⟨418822671, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2771250297792762953⟩ supCol3N6To7S22G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S22G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S22G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S22G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip22_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip22 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip22_head supCol3N6To7Strip22_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S22G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S22G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N6To7Strip23_dbase :
    computeStripDBaseHi supCol3N6To7Strip23.rhoLo supCol3N6To7Strip23.rhoHi supCol3N6To7Strip23.R
      supCol3N6To7Strip23.bRhoHiHi supCol3N6To7Strip23.bRhoLoHi supCol3N6To7Strip23.sRhoLo = some ⟨false, 2813001331880798699⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip23_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip23 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S23G0_head :
    checkSupportHGroupHeader ⟨8, 5⟩ supCol3N6To7S23G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S23G0B0_bds :
    computeSubcellBounds ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩ ⟨false, 2813001331880798699⟩
      ⟨5, 8⟩ ⟨1, 1⟩ supCol3N6To7S23G0B0 =
      some (⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩, ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩, ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩, ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S23G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c
      ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S23G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 50342858217715179⟩, ⟨false, 199924905627227053⟩), (⟨false, 49696162720555321⟩, ⟨false, 188109029128505208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S23G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c
      ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S23G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨781, 1024⟩, [⟨false, 22857142341451020⟩, ⟨false, 15994447604513543⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S23G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c
      ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S23G0B0.highPanels =
      [some ⟨⟨781, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19030946965857327⟩, ⟨false, 17551052434872510⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S23G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5, 8⟩ ⟨1, 1⟩ supCol3N6To7S23G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 50342858217715179⟩, ⟨false, 199924905627227053⟩), (⟨false, 49696162720555321⟩, ⟨false, 188109029128505208⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨781, 1024⟩, [⟨false, 22857142341451020⟩, ⟨false, 15994447604513543⟩]⟩,
      some ⟨⟨781, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19030946965857327⟩, ⟨false, 17551052434872510⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S23G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2813001331880798699⟩ ⟨5, 8⟩ ⟨1, 1⟩ supCol3N6To7S23G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S23G0B0_bds supCol3N6To7Sl06_a0_eq supCol3N6To7Sl06_endN_eq supCol3N6To7Sl06_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S23G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S23G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 263446158144294483⟩, ⟨false, 263446158144294483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S23G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S23G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S23G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S23G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S23G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ supCol3N6To7S23G0B0.c ⟨⟨false, 2813001331880798699⟩, ⟨false, 2813001331880798699⟩⟩ ⟨⟨false, 4586853862943548135⟩, ⟨false, 4586853862943548135⟩⟩ ⟨⟨false, 60198268454239432⟩, ⟨false, 60198268454239432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S23G0B0.highPanels))) = []))))))
    supCol3N6To7S23G0B0_fin

private theorem supCol3N6To7S23G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨31, 20⟩ ⟨8, 5⟩ ⟨17, 5⟩ ⟨644381, 781250⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2813001331880798699⟩ supCol3N6To7S23G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S23G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S23G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S23G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip23_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip23 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip23_head supCol3N6To7Strip23_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S23G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S23G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
