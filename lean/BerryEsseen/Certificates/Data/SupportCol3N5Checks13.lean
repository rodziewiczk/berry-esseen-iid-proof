module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Kernel Verification (Slice 13)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Sl13_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl13_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Sl13_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip13_dbase :
    computeStripDBaseHi supCol3N5Strip13.rhoLo supCol3N5Strip13.rhoHi supCol3N5Strip13.R
      supCol3N5Strip13.bRhoHiHi supCol3N5Strip13.bRhoLoHi supCol3N5Strip13.sRhoLo = some ⟨false, 2472937016998872157⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5Strip13_head :
    checkSupportStripHeader [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip13 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G0_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N5S13G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G0B0_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨41237, 50000⟩ ⟨91237, 100000⟩ supCol3N5S13G0B0 =
      some (⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩, ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩, ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩, ⟨⟨false, 137299560702928952⟩, ⟨false, 137299560702928952⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G0B0_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c
      ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 137299560702928952⟩, ⟨false, 137299560702928952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29790211860080611⟩, ⟨false, 195896113628698348⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G0B0_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c
      ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨47, 64⟩, [⟨false, 8106220320976208⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G0B0_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c
      ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G0B0.highPanels =
      [some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 17404792936114688⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41237, 50000⟩ ⟨91237, 100000⟩ supCol3N5S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 29790211860080611⟩, ⟨false, 195896113628698348⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨47, 64⟩, [⟨false, 8106220320976208⟩]⟩,
      some ⟨⟨47, 64⟩, ⟨1023, 1024⟩, [⟨false, 17404792936114688⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G0B0_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨41237, 50000⟩ ⟨91237, 100000⟩ supCol3N5S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G0B0_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 137299560702928952⟩, ⟨false, 137299560702928952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 137299560702928952⟩, ⟨false, 137299560702928952⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S13G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G0B0.highPanels)) (congrArg₂ List.append supCol3N5S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G0B0.highPanels)) (congrArg₂ List.append supCol3N5S13G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G0B0.c ⟨⟨false, 2449808317493950935⟩, ⟨false, 2449808317493950935⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 16350783027198050⟩, ⟨false, 16350783027198050⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G0B0.highPanels))) = []))))))
    supCol3N5S13G0B0_fin

private theorem supCol3N5S13G0_ok :
    checkSupportHGroupSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N5S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S13G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S13G0B0] at hsc
  cases hsc with
  | head => exact supCol3N5S13G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S13G1_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N5S13G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B0_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B0 =
      some (⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩, ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩, ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩, ⟨⟨false, 121427229623648041⟩, ⟨false, 121427229623648041⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B0_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c
      ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 121427229623648041⟩, ⟨false, 121427229623648041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28059246852976009⟩, ⟨false, 196037478755071987⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B0_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c
      ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨6077, 7168⟩, [⟨false, 18022654187510795⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B0_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c
      ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B0.highPanels =
      [some ⟨⟨6077, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9457583254724042⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 28059246852976009⟩, ⟨false, 196037478755071987⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨6077, 7168⟩, [⟨false, 18022654187510795⟩]⟩,
      some ⟨⟨6077, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9457583254724042⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B0_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B0_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 121427229623648041⟩, ⟨false, 121427229623648041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 121427229623648041⟩, ⟨false, 121427229623648041⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N5S13G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B0.highPanels)) (congrArg₂ List.append supCol3N5S13G1B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B0.highPanels)) (congrArg₂ List.append supCol3N5S13G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B0.c ⟨⟨false, 2453360465028873886⟩, ⟨false, 2453360465028873886⟩⟩ ⟨⟨false, 2174574485615426535⟩, ⟨false, 2174574485615426535⟩⟩ ⟨⟨false, 12788877677411468⟩, ⟨false, 12788877677411468⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B0.highPanels))) = []))))))
    supCol3N5S13G1B0_fin

private theorem supCol3N5S13G1B1_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B1 =
      some (⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩, ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩, ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩, ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B1_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c
      ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 19361434378197862⟩, ⟨false, 188116899921221264⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B1_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c
      ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B1.lowPanels =
      [some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 8749880436327645⟩, ⟨false, 9002011568573751⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B1_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c
      ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨379, 512⟩, [⟨false, 8351001195214670⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B1_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c
      ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B1.highPanels =
      [some ⟨⟨379, 512⟩, ⟨1023, 1024⟩, [⟨false, 17390444639964952⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B1_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 19361434378197862⟩, ⟨false, 188116899921221264⟩)]⟩,
      some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 8749880436327645⟩, ⟨false, 9002011568573751⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨379, 512⟩, [⟨false, 8351001195214670⟩]⟩,
      some ⟨⟨379, 512⟩, ⟨1023, 1024⟩, [⟨false, 17390444639964952⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B1_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B1_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B1_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B1.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 134411626969130325⟩, ⟨false, 134411626969130325⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B1.highPanels)) (congrArg₂ List.append supCol3N5S13G1B1_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B1.highPanels)) (congrArg₂ List.append supCol3N5S13G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B1.c ⟨⟨false, 2471333590086444442⟩, ⟨false, 2471333590086444442⟩⟩ ⟨⟨false, 2128140780294737895⟩, ⟨false, 2128140780294737895⟩⟩ ⟨⟨false, 15670178231821099⟩, ⟨false, 15670178231821099⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B1.highPanels))) = []))))))
    supCol3N5S13G1B1_fin

private theorem supCol3N5S13G1B2_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B2 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩, ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩, ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B2_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17397093662117266⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B2_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11479342111731834⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B2_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 5973437209919775⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B2_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B2.highPanels =
      [some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19308349243621756⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B2_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17397093662117266⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11479342111731834⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨713, 1024⟩, [⟨false, 5973437209919775⟩]⟩,
      some ⟨⟨713, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19308349243621756⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B2_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B2_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B2_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B2.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 141942157119865976⟩, ⟨false, 141942157119865976⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B2.highPanels)) (congrArg₂ List.append supCol3N5S13G1B2_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B2.highPanels)) (congrArg₂ List.append supCol3N5S13G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B2.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2041972829036576183⟩, ⟨false, 2041972829036576183⟩⟩ ⟨⟨false, 17475236507719718⟩, ⟨false, 17475236507719718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B2.highPanels))) = []))))))
    supCol3N5S13G1B2_fin

private theorem supCol3N5S13G1B3_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B3 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩, ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩, ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B3_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11433736030815984⟩, ⟨false, 168629264306985141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B3_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B3.lowPanels =
      [some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17039017549501452⟩, ⟨false, 27889709423185096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B3_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B3.highPanels =
      [some ⟨⟨9, 25⟩, ⟨21, 32⟩, [⟨false, 5270144660303255⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B3_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B3.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20373354998126700⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B3_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5359, 25600⟩, [(⟨false, 11433736030815984⟩, ⟨false, 168629264306985141⟩)]⟩,
      some ⟨⟨5359, 25600⟩, ⟨9, 25⟩, [(⟨false, 17039017549501452⟩, ⟨false, 27889709423185096⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨21, 32⟩, [⟨false, 5270144660303255⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20373354998126700⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B3_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B3_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B3_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B3.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 145881590776604472⟩, ⟨false, 145881590776604472⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B3.highPanels)) (congrArg₂ List.append supCol3N5S13G1B3_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B3.highPanels)) (congrArg₂ List.append supCol3N5S13G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B3.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1959544611301360091⟩, ⟨false, 1959544611301360091⟩⟩ ⟨⟨false, 18458705508116779⟩, ⟨false, 18458705508116779⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B3.highPanels))) = []))))))
    supCol3N5S13G1B3_fin

private theorem supCol3N5S13G1B4_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B4 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩, ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩, ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6664414093821466⟩, ⟨false, 148474443321640228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B4.lowPanels =
      [some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 22021451654669519⟩, ⟨false, 48028188437509888⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B4.highPanels =
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4511014670543419⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B4.highPanels =
      [some ⟨⟨171, 280⟩, ⟨3827, 4096⟩, [⟨false, 18702827710358124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_high2 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S13G1B4.highPanels =
      [some ⟨⟨3827, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2253794886796811⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B4_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B4 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4257, 25600⟩, [(⟨false, 6664414093821466⟩, ⟨false, 148474443321640228⟩)]⟩,
      some ⟨⟨4257, 25600⟩, ⟨9, 25⟩, [(⟨false, 22021451654669519⟩, ⟨false, 48028188437509888⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨171, 280⟩, [⟨false, 4511014670543419⟩]⟩,
      some ⟨⟨171, 280⟩, ⟨3827, 4096⟩, [⟨false, 18702827710358124⟩]⟩,
      some ⟨⟨3827, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2253794886796811⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B4_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B4 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B4_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B4_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B4.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B4_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 147885125874995136⟩, ⟨false, 147885125874995136⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G1B4.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B4.highPanels)) (congrArg₂ List.append supCol3N5S13G1B4_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B4.highPanels)) (congrArg₂ List.append supCol3N5S13G1B4_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S13G1B4.highPanels)) (congrArg₂ List.append supCol3N5S13G1B4_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B4.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1907273708395264869⟩, ⟨false, 1907273708395264869⟩⟩ ⟨⟨false, 18969210278128135⟩, ⟨false, 18969210278128135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S13G1B4.highPanels))) = []))))))))
    supCol3N5S13G1B4_fin

private theorem supCol3N5S13G1B5_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B5 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩, ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩, ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4679488569510204⟩, ⟨false, 135468563796698126⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B5.lowPanels =
      [some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21244841187656334⟩, ⟨false, 58627083867185360⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_low2 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S13G1B5.lowPanels =
      [some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2882308916413697⟩, ⟨false, 2396575864615030⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G1B5.highPanels =
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4383156291592732⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G1B5.highPanels =
      [some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9636316150295199⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_high2 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S13G1B5.highPanels =
      [some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11334814060723697⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G1B5_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B5 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1853, 12800⟩, [(⟨false, 4679488569510204⟩, ⟨false, 135468563796698126⟩)]⟩,
      some ⟨⟨1853, 12800⟩, ⟨16779, 51200⟩, [(⟨false, 21244841187656334⟩, ⟨false, 58627083867185360⟩)]⟩,
      some ⟨⟨16779, 51200⟩, ⟨9, 25⟩, [(⟨false, 2882308916413697⟩, ⟨false, 2396575864615030⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨421, 700⟩, [⟨false, 4383156291592732⟩]⟩,
      some ⟨⟨421, 700⟩, ⟨2539, 3072⟩, [⟨false, 9636316150295199⟩]⟩,
      some ⟨⟨2539, 3072⟩, ⟨1023, 1024⟩, [⟨false, 11334814060723697⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G1B5_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨91237, 100000⟩ ⟨373711, 400000⟩ supCol3N5S13G1B5 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G1B5_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B5_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B5_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S13G1B5.lowPanels)) (congrArg₂ List.append supCol3N5S13G1B5_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 148931892389290975⟩, ⟨false, 148931892389290975⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S13G1B5.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G1B5.highPanels)) (congrArg₂ List.append supCol3N5S13G1B5_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G1B5.highPanels)) (congrArg₂ List.append supCol3N5S13G1B5_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S13G1B5.highPanels)) (congrArg₂ List.append supCol3N5S13G1B5_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G1B5.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 1886293272864988147⟩, ⟨false, 1886293272864988147⟩⟩ ⟨⟨false, 19238697935657900⟩, ⟨false, 19238697935657900⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S13G1B5.highPanels))) = []))))))))
    supCol3N5S13G1B5_fin

private theorem supCol3N5S13G1_ok :
    checkSupportHGroupSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N5S13G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S13G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S13G1B0, supCol3N5S13G1B1, supCol3N5S13G1B2, supCol3N5S13G1B3, supCol3N5S13G1B4, supCol3N5S13G1B5] at hsc
  cases hsc with
  | head => exact supCol3N5S13G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N5S13G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N5S13G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N5S13G1B3_ok
        | tail _ hsc =>
          cases hsc with
          | head => exact supCol3N5S13G1B4_ok
          | tail _ hsc =>
            cases hsc with
            | head => exact supCol3N5S13G1B5_ok
            | tail _ hsc =>
              nomatch hsc

private theorem supCol3N5S13G2_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N5S13G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G2B0_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨373711, 400000⟩ ⟨191237, 200000⟩ supCol3N5S13G2B0 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩, ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩, ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7037, 51200⟩, [(⟨false, 4063165365941582⟩, ⟨false, 130572642260410332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G2B0.lowPanels =
      [some ⟨⟨7037, 51200⟩, ⟨16109, 51200⟩, [(⟨false, 20428080335751631⟩, ⟨false, 62177115712490350⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_low2 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S13G2B0.lowPanels =
      [some ⟨⟨16109, 51200⟩, ⟨37, 100⟩, [(⟨false, 5016700071638310⟩, ⟨false, 4270517420392156⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3836851168652442⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G2B0.highPanels =
      [some ⟨⟨719, 1200⟩, ⟨6101, 7168⟩, [⟨false, 11873022180419505⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_high2 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supCol3N5S13G2B0.highPanels =
      [some ⟨⟨6101, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9127122070279119⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G2B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨373711, 400000⟩ ⟨191237, 200000⟩ supCol3N5S13G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7037, 51200⟩, [(⟨false, 4063165365941582⟩, ⟨false, 130572642260410332⟩)]⟩,
      some ⟨⟨7037, 51200⟩, ⟨16109, 51200⟩, [(⟨false, 20428080335751631⟩, ⟨false, 62177115712490350⟩)]⟩,
      some ⟨⟨16109, 51200⟩, ⟨37, 100⟩, [(⟨false, 5016700071638310⟩, ⟨false, 4270517420392156⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨719, 1200⟩, [⟨false, 3836851168652442⟩]⟩,
      some ⟨⟨719, 1200⟩, ⟨6101, 7168⟩, [⟨false, 11873022180419505⟩]⟩,
      some ⟨⟨6101, 7168⟩, ⟨1023, 1024⟩, [⟨false, 9127122070279119⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G2B0_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨373711, 400000⟩ ⟨191237, 200000⟩ supCol3N5S13G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G2B0_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G2B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G2B0_low1 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S13G2B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G2B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 148503993017040090⟩, ⟨false, 148503993017040090⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S13G2B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G2B0.highPanels)) (congrArg₂ List.append supCol3N5S13G2B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G2B0.highPanels)) (congrArg₂ List.append supCol3N5S13G2B0_high1 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supCol3N5S13G2B0.highPanels)) (congrArg₂ List.append supCol3N5S13G2B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G2B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 19128306527273462⟩, ⟨false, 19128306527273462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supCol3N5S13G2B0.highPanels))) = []))))))))
    supCol3N5S13G2B0_fin

private theorem supCol3N5S13G2_ok :
    checkSupportHGroupSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N5S13G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S13G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S13G2B0] at hsc
  cases hsc with
  | head => exact supCol3N5S13G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N5S13G3_head :
    checkSupportHGroupHeader ⟨97, 80⟩ supCol3N5S13G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G3B0_bds :
    computeSubcellBounds ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩ ⟨false, 2472937016998872157⟩
      ⟨191237, 200000⟩ ⟨1, 1⟩ supCol3N5S13G3B0 =
      some (⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩, ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩, ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩, ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G3B0_low0 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17548327252419822⟩, ⟨false, 183683228272943116⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G3B0_low1 :
    evalSupportLowChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11586876938476051⟩, ⟨false, 13391934783739867⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G3B0_high0 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N5S13G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4824352169005426⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G3B0_high1 :
    evalSupportHighChunk16 [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c
      ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N5S13G3B0.highPanels =
      [some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20327108548770985⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N5S13G3B0_fin :
    checkSupportSubcellHeaderAndFinish [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨191237, 200000⟩ ⟨1, 1⟩ supCol3N5S13G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 17548327252419822⟩, ⟨false, 183683228272943116⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 11586876938476051⟩, ⟨false, 13391934783739867⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨21, 32⟩, [⟨false, 4824352169005426⟩]⟩,
      some ⟨⟨21, 32⟩, ⟨1023, 1024⟩, [⟨false, 20327108548770985⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N5S13G3B0_ok :
    checkSupportSubcellSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ ⟨191237, 200000⟩ ⟨1, 1⟩ supCol3N5S13G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N5S13G3B0_bds supCol3N5Sl13_a0_eq supCol3N5Sl13_endN_eq supCol3N5Sl13_endH_eq
    (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G3B0_low0 (Eq.trans (evalSupportLowChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G3B0.lowPanels)) (congrArg₂ List.append supCol3N5S13G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 143262900146605731⟩, ⟨false, 143262900146605731⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N5S13G3B0.highPanels)) (congrArg₂ List.append supCol3N5S13G3B0_high0 (Eq.trans (evalSupportHighChunks_step [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N5S13G3B0.highPanels)) (congrArg₂ List.append supCol3N5S13G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ supCol3N5S13G3B0.c ⟨⟨false, 2472937016998872157⟩, ⟨false, 2472937016998872157⟩⟩ ⟨⟨false, 2177162092893058778⟩, ⟨false, 2177162092893058778⟩⟩ ⟨⟨false, 17801956574151349⟩, ⟨false, 17801956574151349⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N5S13G3B0.highPanels))) = []))))))
    supCol3N5S13G3B0_fin

private theorem supCol3N5S13G3_ok :
    checkSupportHGroupSpec [5] ⟨155, 128⟩ ⟨97, 80⟩ ⟨13, 5⟩ ⟨233107737, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2472937016998872157⟩ supCol3N5S13G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N5S13G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N5S13G3B0] at hsc
  cases hsc with
  | head => exact supCol3N5S13G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N5Strip13_ok :
    checkSupportStripSpec [5] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N5Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N5Strip13_head supCol3N5Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N5S13G0, supCol3N5S13G1, supCol3N5S13G2, supCol3N5S13G3] at hgrp
  cases hgrp with
  | head => exact supCol3N5S13G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N5S13G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N5S13G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N5S13G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
