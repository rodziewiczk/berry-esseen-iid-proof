module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 14)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl14_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl14_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl14_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip14_dbase :
    computeStripDBaseHi supCol3N5Strip14.rhoLo supCol3N5Strip14.rhoHi supCol3N5Strip14.R
      supCol3N5Strip14.bRhoHiHi supCol3N5Strip14.bRhoLoHi supCol3N5Strip14.sRhoLo = some ⟨false, 2474192819453942596⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip14_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip14 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G0_head :
    checkSupportHGroupHeader ⟨777, 640⟩ supCol3N5S14G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G0B0_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨2574, 3125⟩ ⟨5699, 6250⟩ supCol3N5S14G0B0 =
      some (⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩, ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩, ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩, ⟨⟨false, 137884081301516928⟩, ⟨false, 137884081301516928⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c
      ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 137884081301516928⟩, ⟨false, 137884081301516928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29903387172675261⟩, ⟨false, 195896113628698348⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c
      ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨47, 64⟩, [⟨false, 8210435893153565⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c
      ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G0B0.highPanels =
      [some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 17474653939594986⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨2574, 3125⟩ ⟨5699, 6250⟩ supCol3N5S14G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29903387172675261⟩, ⟨false, 195896113628698348⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨47, 64⟩, [⟨false, 8210435893153565⟩]⟩,
      some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 17474653939594986⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G0B0_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨2574, 3125⟩ ⟨5699, 6250⟩ supCol3N5S14G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G0B0_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 137884081301516928⟩, ⟨false, 137884081301516928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S14G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 137884081301516928⟩, ⟨false, 137884081301516928⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S14G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G0B0.highPanels)) (congrArg₂ List.append supCol3N5S14G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G0B0.highPanels)) (congrArg₂ List.append supCol3N5S14G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G0B0.c ⟨⟨false, 2450998708947457504⟩, ⟨false, 2450998708947457504⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 16490298602632571⟩, ⟨false, 16490298602632571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G0B0.highPanels))) = []))))))
    supCol3N5S14G0B0_fin

private theorem supCol3N5S14G0_ok :
    checkSupportHGroupSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ supCol3N5S14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S14G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S14G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S14G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S14G1_head :
    checkSupportHGroupHeader ⟨777, 640⟩ supCol3N5S14G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B0_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B0 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩, ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩, ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7771, 25600⟩, [(⟨false, 21549693810722517⟩, ⟨false, 191521781547910794⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B0_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B0.lowPanels =
      [some ⟨⟨7771, 25600⟩, ⟨37, 100⟩, [(⟨false, 6196548145314938⟩, ⟨false, 5646705858749552⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1459, 1792⟩, [⟨false, 14261978069095772⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B0.highPanels =
      [some ⟨⟨1459, 1792⟩, ⟨1023, 1024⟩, [⟨false, 12463836768560184⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7771, 25600⟩, [(⟨false, 21549693810722517⟩, ⟨false, 191521781547910794⟩)]⟩,
      some ⟨⟨7771, 25600⟩, ⟨37, 100⟩, [(⟨false, 6196548145314938⟩, ⟨false, 5646705858749552⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1459, 1792⟩, [⟨false, 14261978069095772⟩]⟩,
      some ⟨⟨1459, 1792⟩, ⟨1023, 1024⟩, [⟨false, 12463836768560184⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B0_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B0_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 131127532709578092⟩, ⟨false, 131127532709578092⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B0.highPanels)) (congrArg₂ List.append supCol3N5S14G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B0.highPanels)) (congrArg₂ List.append supCol3N5S14G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 14913790544972855⟩, ⟨false, 14913790544972855⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G1B0.highPanels))) = []))))))
    supCol3N5S14G1B0_fin

private theorem supCol3N5S14G1B1_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B1 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩, ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩, ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17729386288532981⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B1.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11455799483566845⟩, ⟨false, 13390407560756514⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4912160584402657⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B1.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20424129121529110⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17729386288532981⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11455799483566845⟩, ⟨false, 13390407560756514⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4912160584402657⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20424129121529110⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B1_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B1_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 144860609011559086⟩, ⟨false, 144860609011559086⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B1.highPanels)) (congrArg₂ List.append supCol3N5S14G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B1.highPanels)) (congrArg₂ List.append supCol3N5S14G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B1.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 18201235695014349⟩, ⟨false, 18201235695014349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G1B1.highPanels))) = []))))))
    supCol3N5S14G1B1_fin

private theorem supCol3N5S14G1B2_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B2 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩, ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩, ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4999566752586619⟩, ⟨false, 137882283849065344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B2.lowPanels =
      [some ⟨⟨1901, 12800⟩, ⟨18377, 51200⟩, [(⟨false, 23751820975152610⟩, ⟨false, 58554989514119525⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_low2 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B2.lowPanels =
      [some ⟨⟨18377, 51200⟩, ⟨37, 100⟩, [(⟨false, 851681003202560⟩, ⟨false, 593675409362639⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 3988479918337124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B2.highPanels =
      [some ⟨⟨1463, 2400⟩, ⟨431, 448⟩, [⟨false, 20281529823456177⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_high2 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B2.highPanels =
      [some ⟨⟨431, 448⟩, ⟨1023, 1024⟩, [⟨false, 793618194681643⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1901, 12800⟩, [(⟨false, 4999566752586619⟩, ⟨false, 137882283849065344⟩)]⟩,
      some ⟨⟨1901, 12800⟩, ⟨18377, 51200⟩, [(⟨false, 23751820975152610⟩, ⟨false, 58554989514119525⟩)]⟩,
      some ⟨⟨18377, 51200⟩, ⟨37, 100⟩, [(⟨false, 851681003202560⟩, ⟨false, 593675409362639⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1463, 2400⟩, [⟨false, 3988479918337124⟩]⟩,
      some ⟨⟨1463, 2400⟩, ⟨431, 448⟩, [⟨false, 20281529823456177⟩]⟩,
      some ⟨⟨431, 448⟩, ⟨1023, 1024⟩, [⟨false, 793618194681643⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B2_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B2_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B2_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B2_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 148752491267203192⟩, ⟨false, 148752491267203192⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B2.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B2.highPanels)) (congrArg₂ List.append supCol3N5S14G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B2.highPanels)) (congrArg₂ List.append supCol3N5S14G1B2_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B2.highPanels)) (congrArg₂ List.append supCol3N5S14G1B2_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B2.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2071719203071581111⟩, ⟨false, 2071719203071581111⟩⟩ ⟨⟨false, 19192376557972958⟩, ⟨false, 19192376557972958⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B2.highPanels))) = []))))))))
    supCol3N5S14G1B2_fin

private theorem supCol3N5S14G1B3_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B3 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩, ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩, ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003655398917⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B3.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_low2 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B3.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4015868678648530⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B3.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_high2 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B3.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003655398917⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4015868678648530⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B3_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B3_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B3_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B3_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B3.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B3.highPanels)) (congrArg₂ List.append supCol3N5S14G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B3.highPanels)) (congrArg₂ List.append supCol3N5S14G1B3_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B3.highPanels)) (congrArg₂ List.append supCol3N5S14G1B3_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B3.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2025155068051447774⟩, ⟨false, 2025155068051447774⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B3.highPanels))) = []))))))))
    supCol3N5S14G1B3_fin

private theorem supCol3N5S14G1B4_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B4 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩, ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩, ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003653286056⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B4.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_low2 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B4.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4013193412940167⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B4.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B4.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003653286056⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4013193412940167⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B4_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B4_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B4_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B4_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B4.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B4.highPanels)) (congrArg₂ List.append supCol3N5S14G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B4.highPanels)) (congrArg₂ List.append supCol3N5S14G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B4.highPanels)) (congrArg₂ List.append supCol3N5S14G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B4.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2006437829853524635⟩, ⟨false, 2006437829853524635⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B4.highPanels))) = []))))))))
    supCol3N5S14G1B4_fin

private theorem supCol3N5S14G1B5_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B5 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩, ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩, ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003652735709⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B5.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4012515379532610⟩, ⟨false, 3482256044461317⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B5.highPanels =
      [some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B5.highPanels =
      [some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003652735709⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨4057, 12800⟩, [(⟨false, 20196706210781094⟩, ⟨false, 57538743088168286⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 4012515379532610⟩, ⟨false, 3482256044461317⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4612841783884846⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨10421, 12288⟩, [⟨false, 11539142939353620⟩]⟩,
      some ⟨⟨10421, 12288⟩, ⟨1023, 1024⟩, [⟨false, 9429967842288933⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B5_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B5_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B5.highPanels)) (congrArg₂ List.append supCol3N5S14G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B5.highPanels)) (congrArg₂ List.append supCol3N5S14G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B5.highPanels)) (congrArg₂ List.append supCol3N5S14G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B5.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2001603508647630780⟩, ⟨false, 2001603508647630780⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B5.highPanels))) = []))))))))
    supCol3N5S14G1B5_fin

private theorem supCol3N5S14G1B6_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B6 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩, ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩, ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003647523579⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B6.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21317613723130588⟩, ⟨false, 58627083867185360⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_low2 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B6.lowPanels =
      [some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2900307259910872⟩, ⟨false, 2396575864615030⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G1B6.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4493532989022427⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G1B6.highPanels =
      [some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9708764942135190⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_high2 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S14G1B6.highPanels =
      [some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11368622294584889⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G1B6_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B6 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4697003647523579⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21317613723130588⟩, ⟨false, 58627083867185360⟩)]⟩,
      some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2900307259910872⟩, ⟨false, 2396575864615030⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4493532989022427⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9708764942135190⟩]⟩,
      some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11368622294584889⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G1B6_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨5699, 6250⟩ ⟨11949, 12500⟩ supCol3N5S14G1B6 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G1B6_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B6_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B6_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B6.lowPanels)) (congrArg₂ List.append supCol3N5S14G1B6_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 149510137695271531⟩, ⟨false, 149510137695271531⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B6.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G1B6.highPanels)) (congrArg₂ List.append supCol3N5S14G1B6_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G1B6.highPanels)) (congrArg₂ List.append supCol3N5S14G1B6_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S14G1B6.highPanels)) (congrArg₂ List.append supCol3N5S14G1B6_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G1B6.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 1956620555713509473⟩, ⟨false, 1956620555713509473⟩⟩ ⟨⟨false, 19388380895264551⟩, ⟨false, 19388380895264551⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S14G1B6.highPanels))) = []))))))))
    supCol3N5S14G1B6_fin

private theorem supCol3N5S14G1_ok :
    checkSupportHGroupSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ supCol3N5S14G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S14G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S14G1B0, supCol3N5S14G1B1, supCol3N5S14G1B2, supCol3N5S14G1B3, supCol3N5S14G1B4, supCol3N5S14G1B5, supCol3N5S14G1B6] at hsc
  cases hsc with
  | head => exact supCol3N5S14G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S14G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S14G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S14G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S14G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S14G1B5_ok
            | tail _ hsc =>
              cases hsc with
              | head => exact supCol3N5S14G1B6_ok
              | tail _ hsc =>
                nomatch hsc

private theorem supCol3N5S14G2_head :
    checkSupportHGroupHeader ⟨777, 640⟩ supCol3N5S14G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G2B0_bds :
    computeSubcellBounds ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩ ⟨false, 2474192819453942596⟩
      ⟨11949, 12500⟩ ⟨1, 1⟩ supCol3N5S14G2B0 =
      some (⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩, ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩, ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩, ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17609625138942664⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G2B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11627469836309890⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S14G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4873770135622505⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c
      ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S14G2B0.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20424129121529110⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S14G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11949, 12500⟩ ⟨1, 1⟩ supCol3N5S14G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17609625138942664⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11627469836309890⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4873770135622505⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20424129121529110⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S14G2B0_ok :
    checkSupportSubcellSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ ⟨11949, 12500⟩ ⟨1, 1⟩ supCol3N5S14G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S14G2B0_bds supCol3N5Sl14_a0_eq supCol3N5Sl14_endN_eq supCol3N5Sl14_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S14G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S14G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 143815720384337709⟩, ⟨false, 143815720384337709⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S14G2B0.highPanels)) (congrArg₂ List.append supCol3N5S14G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S14G2B0.highPanels)) (congrArg₂ List.append supCol3N5S14G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ supCol3N5S14G2B0.c ⟨⟨false, 2474192819453942596⟩, ⟨false, 2474192819453942596⟩⟩ ⟨⟨false, 2184693273689280922⟩, ⟨false, 2184693273689280922⟩⟩ ⟨⟨false, 17939609372382225⟩, ⟨false, 17939609372382225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S14G2B0.highPanels))) = []))))))
    supCol3N5S14G2B0_fin

private theorem supCol3N5S14G2_ok :
    checkSupportHGroupSpec [5] ⟨97, 80⟩ ⟨777, 640⟩ ⟨13, 5⟩ ⟨931957683, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2474192819453942596⟩ supCol3N5S14G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S14G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S14G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S14G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip14_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip14 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip14_head supCol3N5Strip14_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S14G0, supCol3N5S14G1, supCol3N5S14G2] at hgrp
  cases hgrp with
  | head => exact supCol3N5S14G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S14G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S14G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
