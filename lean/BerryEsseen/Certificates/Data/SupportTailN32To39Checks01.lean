module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN32To39Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `32 ≤ n ≤ 39` on `[19/10, 83/10]` (`R = 2r + 5/2`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN32To39Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip04_dbase :
    computeStripDBaseHi supTailN32To39Strip04.rhoLo supTailN32To39Strip04.rhoHi supTailN32To39Strip04.R
      supTailN32To39Strip04.bRhoHiHi supTailN32To39Strip04.bRhoLoHi supTailN32To39Strip04.sRhoLo = some ⟨false, 5031773814066719895⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip04_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G0_head :
    checkSupportHGroupHeader ⟨31, 10⟩ supTailN32To39S04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G0B0_bds :
    computeSubcellBounds ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩ ⟨false, 5031773814066719895⟩
      ⟨16129, 50000⟩ ⟨66129, 100000⟩ supTailN32To39S04G0B0 =
      some (⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩, ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩, ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩, ⟨⟨false, 586287695409488889⟩, ⟨false, 586287695409488889⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c
      ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 586287695409488889⟩, ⟨false, 586287695409488889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 52301327985630291⟩, ⟨false, 140262348642414390⟩), (⟨false, 52067311044469068⟩, ⟨false, 138432512858197487⟩), (⟨false, 51814835234473269⟩, ⟨false, 136667002526577404⟩), (⟨false, 51546726157363132⟩, ⟨false, 134962559808316220⟩), (⟨false, 51265476365519510⟩, ⟨false, 133316125555946931⟩), (⟨false, 50973350948622748⟩, ⟨false, 131724825809415148⟩), (⟨false, 50672384202113561⟩, ⟨false, 130185959273969068⟩), (⟨false, 50364400692277453⟩, ⟨false, 128696985705599739⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c
      ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G0B0.highPanels =
      [some ⟨⟨27, 100⟩, ⟨1685, 2048⟩, [⟨false, 16061734509478988⟩, ⟨false, 14925735115119109⟩, ⟨false, 13892158160003588⟩, ⟨false, 12950593598657468⟩, ⟨false, 12091758431963033⟩, ⟨false, 11307369061887010⟩, ⟨false, 10590028663409265⟩, ⟨false, 9933127748421236⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c
      ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S04G0B0.highPanels =
      [some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9274616255225902⟩, ⟨false, 9108027192716488⟩, ⟨false, 8946034457824286⟩, ⟨false, 8788490542445310⟩, ⟨false, 8635253018811392⟩, ⟨false, 8486251605683121⟩, ⟨false, 8342926234016663⟩, ⟨false, 8203587095242805⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16129, 50000⟩ ⟨66129, 100000⟩ supTailN32To39S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 52301327985630291⟩, ⟨false, 140262348642414390⟩), (⟨false, 52067311044469068⟩, ⟨false, 138432512858197487⟩), (⟨false, 51814835234473269⟩, ⟨false, 136667002526577404⟩), (⟨false, 51546726157363132⟩, ⟨false, 134962559808316220⟩), (⟨false, 51265476365519510⟩, ⟨false, 133316125555946931⟩), (⟨false, 50973350948622748⟩, ⟨false, 131724825809415148⟩), (⟨false, 50672384202113561⟩, ⟨false, 130185959273969068⟩), (⟨false, 50364400692277453⟩, ⟨false, 128696985705599739⟩)]⟩]
      [some ⟨⟨27, 100⟩, ⟨1685, 2048⟩, [⟨false, 16061734509478988⟩, ⟨false, 14925735115119109⟩, ⟨false, 13892158160003588⟩, ⟨false, 12950593598657468⟩, ⟨false, 12091758431963033⟩, ⟨false, 11307369061887010⟩, ⟨false, 10590028663409265⟩, ⟨false, 9933127748421236⟩]⟩,
      some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9274616255225902⟩, ⟨false, 9108027192716488⟩, ⟨false, 8946034457824286⟩, ⟨false, 8788490542445310⟩, ⟨false, 8635253018811392⟩, ⟨false, 8486251605683121⟩, ⟨false, 8342926234016663⟩, ⟨false, 8203587095242805⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ ⟨16129, 50000⟩ ⟨66129, 100000⟩ supTailN32To39S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S04G0B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 586287695409488889⟩, ⟨false, 586287695409488889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 586287695409488889⟩, ⟨false, 586287695409488889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S04G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G0B0.c ⟨⟨false, 4336472126062687463⟩, ⟨false, 4336472126062687463⟩⟩ ⟨⟨false, 24176540721099761201⟩, ⟨false, 24176540721099761201⟩⟩ ⟨⟨false, 298141079349356646⟩, ⟨false, 298141079349356646⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S04G0B0.highPanels))) = []))))))
    supTailN32To39S04G0B0_fin

private theorem supTailN32To39S04G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ supTailN32To39S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S04G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S04G1_head :
    checkSupportHGroupHeader ⟨31, 10⟩ supTailN32To39S04G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G1B0_bds :
    computeSubcellBounds ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩ ⟨false, 5031773814066719895⟩
      ⟨66129, 100000⟩ ⟨166129, 200000⟩ supTailN32To39S04G1B0 =
      some (⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩, ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩, ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩, ⟨⟨false, 581965150329505982⟩, ⟨false, 581965150329505982⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G1B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c
      ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 581965150329505982⟩, ⟨false, 581965150329505982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 49324752020881655⟩, ⟨false, 143876519997794949⟩), (⟨false, 49101605282118036⟩, ⟨false, 142026802374979847⟩), (⟨false, 48856936956132045⟩, ⟨false, 140240200797584655⟩), (⟨false, 48593514415610190⟩, ⟨false, 138513638968588125⟩), (⟨false, 48313849643801896⟩, ⟨false, 136844219987558787⟩), (⟨false, 48020220836839363⟩, ⟨false, 135229214743464603⟩), (⟨false, 47714735531487904⟩, ⟨false, 133666051108880569⟩), (⟨false, 47399229343180043⟩, ⟨false, 132152303877855427⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G1B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c
      ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G1B0.highPanels =
      [some ⟨⟨27, 100⟩, ⟨6359, 8192⟩, [⟨false, 15558748179318665⟩, ⟨false, 14308702625525401⟩, ⟨false, 13170860636249544⟩, ⟨false, 12134370123804763⟩, ⟨false, 11189487126475525⟩, ⟨false, 10327457693808762⟩, ⟨false, 9540412814097426⟩, ⟨false, 8821274901394182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G1B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c
      ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S04G1B0.highPanels =
      [some ⟨⟨6359, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12475776419178733⟩, ⟨false, 12209118086543295⟩, ⟨false, 11951577266407277⟩, ⟨false, 11702785783419175⟩, ⟨false, 11462391688121687⟩, ⟨false, 11230058504359507⟩, ⟨false, 11005464512702288⟩, ⟨false, 10788302068123975⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨66129, 100000⟩ ⟨166129, 200000⟩ supTailN32To39S04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨27, 100⟩, [(⟨false, 49324752020881655⟩, ⟨false, 143876519997794949⟩), (⟨false, 49101605282118036⟩, ⟨false, 142026802374979847⟩), (⟨false, 48856936956132045⟩, ⟨false, 140240200797584655⟩), (⟨false, 48593514415610190⟩, ⟨false, 138513638968588125⟩), (⟨false, 48313849643801896⟩, ⟨false, 136844219987558787⟩), (⟨false, 48020220836839363⟩, ⟨false, 135229214743464603⟩), (⟨false, 47714735531487904⟩, ⟨false, 133666051108880569⟩), (⟨false, 47399229343180043⟩, ⟨false, 132152303877855427⟩)]⟩]
      [some ⟨⟨27, 100⟩, ⟨6359, 8192⟩, [⟨false, 15558748179318665⟩, ⟨false, 14308702625525401⟩, ⟨false, 13170860636249544⟩, ⟨false, 12134370123804763⟩, ⟨false, 11189487126475525⟩, ⟨false, 10327457693808762⟩, ⟨false, 9540412814097426⟩, ⟨false, 8821274901394182⟩]⟩,
      some ⟨⟨6359, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12475776419178733⟩, ⟨false, 12209118086543295⟩, ⟨false, 11951577266407277⟩, ⟨false, 11702785783419175⟩, ⟨false, 11462391688121687⟩, ⟨false, 11230058504359507⟩, ⟨false, 11005464512702288⟩, ⟨false, 10788302068123975⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G1B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ ⟨66129, 100000⟩ ⟨166129, 200000⟩ supTailN32To39S04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S04G1B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 581965150329505982⟩, ⟨false, 581965150329505982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S04G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 581965150329505982⟩, ⟨false, 581965150329505982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S04G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S04G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G1B0.c ⟨⟨false, 4502201416634263263⟩, ⟨false, 4502201416634263263⟩⟩ ⟨⟨false, 25617564310142082733⟩, ⟨false, 25617564310142082733⟩⟩ ⟨⟨false, 293761053848620460⟩, ⟨false, 293761053848620460⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S04G1B0.highPanels))) = []))))))
    supTailN32To39S04G1B0_fin

private theorem supTailN32To39S04G1_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ supTailN32To39S04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S04G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S04G1B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S04G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S04G2_head :
    checkSupportHGroupHeader ⟨31, 10⟩ supTailN32To39S04G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G2B0_bds :
    computeSubcellBounds ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩ ⟨false, 5031773814066719895⟩
      ⟨166129, 200000⟩ ⟨1, 1⟩ supTailN32To39S04G2B0 =
      some (⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩, ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩, ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩, ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G2B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c
      ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4207, 25600⟩, [(⟨false, 19949508738658481⟩, ⟨false, 129829162958029483⟩), (⟨false, 20233636139402531⟩, ⟨false, 128819690615949609⟩), (⟨false, 20504410820848527⟩, ⟨false, 127826954385385508⟩), (⟨false, 20762307539170211⟩, ⟨false, 126850601896820102⟩), (⟨false, 21007773980518622⟩, ⟨false, 125890289091378768⟩), (⟨false, 21241245277308646⟩, ⟨false, 124945680011777389⟩), (⟨false, 21463144375202070⟩, ⟨false, 124016446598746520⟩), (⟨false, 21673880471369457⟩, ⟨false, 123102268492784295⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G2B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c
      ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S04G2B0.lowPanels =
      [some ⟨⟨4207, 25600⟩, ⟨7, 25⟩, [(⟨false, 26938165968777449⟩, ⟨false, 18198177437190065⟩), (⟨false, 26358462565010333⟩, ⟨false, 17295714841977760⟩), (⟨false, 25772337071407344⟩, ⟨false, 16441845858087402⟩), (⟨false, 25182112962334740⟩, ⟨false, 15633732256877503⟩), (⟨false, 24589874471643471⟩, ⟨false, 14868714299198007⟩), (⟨false, 23997493057611453⟩, ⟨false, 14144298786880654⟩), (⟨false, 23406633549275083⟩, ⟨false, 13458147955204858⟩), (⟨false, 22818739922920618⟩, ⟨false, 12808069144794915⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G2B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c
      ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S04G2B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨165, 256⟩, [⟨false, 12133077926218070⟩, ⟨false, 11083863564325758⟩, ⟨false, 10130573499797944⟩, ⟨false, 9263973076472656⟩, ⟨false, 8475758255253879⟩, ⟨false, 7758458118591449⟩, ⟨false, 7105347919954949⟩, ⟨false, 6510371508231441⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G2B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c
      ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S04G2B0.highPanels =
      [some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 14820060031301965⟩, ⟨false, 14321966607312986⟩, ⟨false, 13851822778362274⟩, ⟨false, 13407669825166414⟩, ⟨false, 12987704207287503⟩, ⟨false, 12590264309457340⟩, ⟨false, 12213818377013241⟩, ⟨false, 11856953530074371⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨166129, 200000⟩ ⟨1, 1⟩ supTailN32To39S04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4207, 25600⟩, [(⟨false, 19949508738658481⟩, ⟨false, 129829162958029483⟩), (⟨false, 20233636139402531⟩, ⟨false, 128819690615949609⟩), (⟨false, 20504410820848527⟩, ⟨false, 127826954385385508⟩), (⟨false, 20762307539170211⟩, ⟨false, 126850601896820102⟩), (⟨false, 21007773980518622⟩, ⟨false, 125890289091378768⟩), (⟨false, 21241245277308646⟩, ⟨false, 124945680011777389⟩), (⟨false, 21463144375202070⟩, ⟨false, 124016446598746520⟩), (⟨false, 21673880471369457⟩, ⟨false, 123102268492784295⟩)]⟩,
      some ⟨⟨4207, 25600⟩, ⟨7, 25⟩, [(⟨false, 26938165968777449⟩, ⟨false, 18198177437190065⟩), (⟨false, 26358462565010333⟩, ⟨false, 17295714841977760⟩), (⟨false, 25772337071407344⟩, ⟨false, 16441845858087402⟩), (⟨false, 25182112962334740⟩, ⟨false, 15633732256877503⟩), (⟨false, 24589874471643471⟩, ⟨false, 14868714299198007⟩), (⟨false, 23997493057611453⟩, ⟨false, 14144298786880654⟩), (⟨false, 23406633549275083⟩, ⟨false, 13458147955204858⟩), (⟨false, 22818739922920618⟩, ⟨false, 12808069144794915⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨165, 256⟩, [⟨false, 12133077926218070⟩, ⟨false, 11083863564325758⟩, ⟨false, 10130573499797944⟩, ⟨false, 9263973076472656⟩, ⟨false, 8475758255253879⟩, ⟨false, 7758458118591449⟩, ⟨false, 7105347919954949⟩, ⟨false, 6510371508231441⟩]⟩,
      some ⟨⟨165, 256⟩, ⟨1023, 1024⟩, [⟨false, 14820060031301965⟩, ⟨false, 14321966607312986⟩, ⟨false, 13851822778362274⟩, ⟨false, 13407669825166414⟩, ⟨false, 12987704207287503⟩, ⟨false, 12590264309457340⟩, ⟨false, 12213818377013241⟩, ⟨false, 11856953530074371⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S04G2B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ ⟨166129, 200000⟩ ⟨1, 1⟩ supTailN32To39S04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S04G2B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G2B0.lowPanels)) (congrArg₂ List.append supTailN32To39S04G2B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S04G2B0.lowPanels)) (congrArg₂ List.append supTailN32To39S04G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 573893914794887302⟩, ⟨false, 573893914794887302⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S04G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S04G2B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S04G2B0.highPanels)) (congrArg₂ List.append supTailN32To39S04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ supTailN32To39S04G2B0.c ⟨⟨false, 4603375360539413830⟩, ⟨false, 4603375360539413830⟩⟩ ⟨⟨false, 25914291849581008733⟩, ⟨false, 25914291849581008733⟩⟩ ⟨⟨false, 285669253390249752⟩, ⟨false, 285669253390249752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S04G2B0.highPanels))) = []))))))
    supTailN32To39S04G2B0_fin

private theorem supTailN32To39S04G2_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨27, 10⟩ ⟨31, 10⟩ ⟨87, 10⟩ ⟨21928541, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5031773814066719895⟩ supTailN32To39S04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S04G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S04G2B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S04G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip04_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip04_head supTailN32To39Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S04G0, supTailN32To39S04G1, supTailN32To39S04G2] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN32To39S04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN32To39S04G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN32To39Strip05_dbase :
    computeStripDBaseHi supTailN32To39Strip05.rhoLo supTailN32To39Strip05.rhoHi supTailN32To39Strip05.R
      supTailN32To39Strip05.bRhoHiHi supTailN32To39Strip05.bRhoLoHi supTailN32To39Strip05.sRhoLo = some ⟨false, 5520673621509465812⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip05_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S05G0_head :
    checkSupportHGroupHeader ⟨7, 2⟩ supTailN32To39S05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S05G0B0_bds :
    computeSubcellBounds ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩ ⟨false, 5520673621509465812⟩
      ⟨28571, 100000⟩ ⟨128571, 200000⟩ supTailN32To39S05G0B0 =
      some (⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩, ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩, ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩, ⟨⟨false, 665639541039271464⟩, ⟨false, 665639541039271464⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c
      ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 665639541039271464⟩, ⟨false, 665639541039271464⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 62611861085763000⟩, ⟨false, 152457303008441949⟩), (⟨false, 62629753826976901⟩, ⟨false, 150541614638569406⟩), (⟨false, 62619436800110679⟩, ⟨false, 148689531850283366⟩), (⟨false, 62584071286037462⟩, ⟨false, 146898067822354736⟩), (⟨false, 62526550443112891⟩, ⟨false, 145164402612471024⟩), (⟨false, 62449520451878211⟩, ⟨false, 143485872847611354⟩), (⟨false, 62355400038095177⟩, ⟨false, 141859962092492684⟩), (⟨false, 62246398497060774⟩, ⟨false, 140284291849624337⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c
      ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S05G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨1685, 2048⟩, [⟨false, 23232021511741595⟩, ⟨false, 21633219766695293⟩, ⟨false, 20163320902150057⟩, ⟨false, 18811011299959933⟩, ⟨false, 17566022660221332⟩, ⟨false, 16419031694652376⟩, ⟨false, 15361569746926436⟩, ⟨false, 14385941332038463⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c
      ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S05G0B0.highPanels =
      [some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10420754122752539⟩, ⟨false, 10260399478486650⟩, ⟨false, 10103739658593647⟩, ⟨false, 9950676963834746⟩, ⟨false, 9801116451181978⟩, ⟨false, 9654965853167852⟩, ⟨false, 9512135499651408⟩, ⟨false, 9372538241926801⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨28571, 100000⟩ ⟨128571, 200000⟩ supTailN32To39S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 62611861085763000⟩, ⟨false, 152457303008441949⟩), (⟨false, 62629753826976901⟩, ⟨false, 150541614638569406⟩), (⟨false, 62619436800110679⟩, ⟨false, 148689531850283366⟩), (⟨false, 62584071286037462⟩, ⟨false, 146898067822354736⟩), (⟨false, 62526550443112891⟩, ⟨false, 145164402612471024⟩), (⟨false, 62449520451878211⟩, ⟨false, 143485872847611354⟩), (⟨false, 62355400038095177⟩, ⟨false, 141859962092492684⟩), (⟨false, 62246398497060774⟩, ⟨false, 140284291849624337⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨1685, 2048⟩, [⟨false, 23232021511741595⟩, ⟨false, 21633219766695293⟩, ⟨false, 20163320902150057⟩, ⟨false, 18811011299959933⟩, ⟨false, 17566022660221332⟩, ⟨false, 16419031694652376⟩, ⟨false, 15361569746926436⟩, ⟨false, 14385941332038463⟩]⟩,
      some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10420754122752539⟩, ⟨false, 10260399478486650⟩, ⟨false, 10103739658593647⟩, ⟨false, 9950676963834746⟩, ⟨false, 9801116451181978⟩, ⟨false, 9654965853167852⟩, ⟨false, 9512135499651408⟩, ⟨false, 9372538241926801⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S05G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5520673621509465812⟩ ⟨28571, 100000⟩ ⟨128571, 200000⟩ supTailN32To39S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S05G0B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 665639541039271464⟩, ⟨false, 665639541039271464⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S05G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 665639541039271464⟩, ⟨false, 665639541039271464⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S05G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S05G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G0B0.c ⟨⟨false, 4776386619967999029⟩, ⟨false, 4776386619967999029⟩⟩ ⟨⟨false, 30904802008538923013⟩, ⟨false, 30904802008538923013⟩⟩ ⟨⟨false, 384307168202282326⟩, ⟨false, 384307168202282326⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S05G0B0.highPanels))) = []))))))
    supTailN32To39S05G0B0_fin

private theorem supTailN32To39S05G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5520673621509465812⟩ supTailN32To39S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S05G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN32To39S05G1_head :
    checkSupportHGroupHeader ⟨7, 2⟩ supTailN32To39S05G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S05G1B0_bds :
    computeSubcellBounds ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩ ⟨false, 5520673621509465812⟩
      ⟨128571, 200000⟩ ⟨1, 1⟩ supTailN32To39S05G1B0 =
      some (⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩, ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩, ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩, ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c
      ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 9085715231563892⟩, ⟨false, 113993873442201145⟩), (⟨false, 9293628538146712⟩, ⟨false, 113516769625902806⟩), (⟨false, 9497710669729599⟩, ⟨false, 113043556289040306⟩), (⟨false, 9698022261571822⟩, ⟨false, 112574222972325300⟩), (⟨false, 9894624027164132⟩, ⟨false, 112108708181191583⟩), (⟨false, 10087571420203430⟩, ⟨false, 111646969426702290⟩), (⟨false, 10276921624723398⟩, ⟨false, 111188969097009253⟩), (⟨false, 10462731224543449⟩, ⟨false, 110734670226518316⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c
      ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S05G1B0.lowPanels =
      [some ⟨⟨313, 2560⟩, ⟨677, 2560⟩, [(⟨false, 37003559922316223⟩, ⟨false, 45476731163201845⟩), (⟨false, 36824849417442108⟩, ⟨false, 44103567437878205⟩), (⟨false, 36618992560634479⟩, ⟨false, 42779587075359083⟩), (⟨false, 36388434431639358⟩, ⟨false, 41502749950094608⟩), (⟨false, 36135400669156842⟩, ⟨false, 40271110445727412⟩), (⟨false, 35862006894272252⟩, ⟨false, 39082812723628715⟩), (⟨false, 35570229950253529⟩, ⟨false, 37936086241394583⟩), (⟨false, 35261876847480170⟩, ⟨false, 36829241507586054⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_low2 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c
      ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN32To39S05G1B0.lowPanels =
      [some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 8504238381434051⟩, ⟨false, 2574964558424827⟩), (⟨false, 8218581025321637⟩, ⟨false, 2384090292665023⟩), (⟨false, 7935488873091880⟩, ⟨false, 2207439159623937⟩), (⟨false, 7655784690757380⟩, ⟨false, 2043945838300414⟩), (⟨false, 7380168093925203⟩, ⟨false, 1892625203154908⟩), (⟨false, 7109259816020904⟩, ⟨false, 1752566257690250⟩), (⟨false, 6843572288321354⟩, ⟨false, 1622926529076158⟩), (⟨false, 6583515531600911⟩, ⟨false, 1502926888622585⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c
      ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S05G1B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨9261, 16000⟩, [⟨false, 16442171125025309⟩, ⟨false, 15191807381737252⟩, ⟨false, 14039742310814028⟩, ⟨false, 12977999857296530⟩, ⟨false, 11999270235447192⟩, ⟨false, 11096852814475843⟩, ⟨false, 10264604011067617⟩, ⟨false, 9496889741410622⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c
      ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S05G1B0.highPanels =
      [some ⟨⟨9261, 16000⟩, ⟨1023, 1024⟩, [⟨false, 21502749292039398⟩, ⟨false, 20762658843436172⟩, ⟨false, 20063951307645271⟩, ⟨false, 19403790244946656⟩, ⟨false, 18779554918690867⟩, ⟨false, 18188822871640555⟩, ⟨false, 17629353964724074⟩, ⟨false, 17099201613085031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨128571, 200000⟩ ⟨1, 1⟩ supTailN32To39S05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨313, 2560⟩, [(⟨false, 9085715231563892⟩, ⟨false, 113993873442201145⟩), (⟨false, 9293628538146712⟩, ⟨false, 113516769625902806⟩), (⟨false, 9497710669729599⟩, ⟨false, 113043556289040306⟩), (⟨false, 9698022261571822⟩, ⟨false, 112574222972325300⟩), (⟨false, 9894624027164132⟩, ⟨false, 112108708181191583⟩), (⟨false, 10087571420203430⟩, ⟨false, 111646969426702290⟩), (⟨false, 10276921624723398⟩, ⟨false, 111188969097009253⟩), (⟨false, 10462731224543449⟩, ⟨false, 110734670226518316⟩)]⟩,
      some ⟨⟨313, 2560⟩, ⟨677, 2560⟩, [(⟨false, 37003559922316223⟩, ⟨false, 45476731163201845⟩), (⟨false, 36824849417442108⟩, ⟨false, 44103567437878205⟩), (⟨false, 36618992560634479⟩, ⟨false, 42779587075359083⟩), (⟨false, 36388434431639358⟩, ⟨false, 41502749950094608⟩), (⟨false, 36135400669156842⟩, ⟨false, 40271110445727412⟩), (⟨false, 35862006894272252⟩, ⟨false, 39082812723628715⟩), (⟨false, 35570229950253529⟩, ⟨false, 37936086241394583⟩), (⟨false, 35261876847480170⟩, ⟨false, 36829241507586054⟩)]⟩,
      some ⟨⟨677, 2560⟩, ⟨3, 10⟩, [(⟨false, 8504238381434051⟩, ⟨false, 2574964558424827⟩), (⟨false, 8218581025321637⟩, ⟨false, 2384090292665023⟩), (⟨false, 7935488873091880⟩, ⟨false, 2207439159623937⟩), (⟨false, 7655784690757380⟩, ⟨false, 2043945838300414⟩), (⟨false, 7380168093925203⟩, ⟨false, 1892625203154908⟩), (⟨false, 7109259816020904⟩, ⟨false, 1752566257690250⟩), (⟨false, 6843572288321354⟩, ⟨false, 1622926529076158⟩), (⟨false, 6583515531600911⟩, ⟨false, 1502926888622585⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨9261, 16000⟩, [⟨false, 16442171125025309⟩, ⟨false, 15191807381737252⟩, ⟨false, 14039742310814028⟩, ⟨false, 12977999857296530⟩, ⟨false, 11999270235447192⟩, ⟨false, 11096852814475843⟩, ⟨false, 10264604011067617⟩, ⟨false, 9496889741410622⟩]⟩,
      some ⟨⟨9261, 16000⟩, ⟨1023, 1024⟩, [⟨false, 21502749292039398⟩, ⟨false, 20762658843436172⟩, ⟨false, 20063951307645271⟩, ⟨false, 19403790244946656⟩, ⟨false, 18779554918690867⟩, ⟨false, 18188822871640555⟩, ⟨false, 17629353964724074⟩, ⟨false, 17099201613085031⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S05G1B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5520673621509465812⟩ ⟨128571, 200000⟩ ⟨1, 1⟩ supTailN32To39S05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S05G1B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S05G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S05G1B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S05G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S05G1B0_low1 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN32To39S05G1B0.lowPanels)) (congrArg₂ List.append supTailN32To39S05G1B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 661095950254266487⟩, ⟨false, 661095950254266487⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN32To39S05G1B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S05G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S05G1B0.highPanels)) (congrArg₂ List.append supTailN32To39S05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ supTailN32To39S05G1B0.c ⟨⟨false, 5138860826538367160⟩, ⟨false, 5138860826538367160⟩⟩ ⟨⟨false, 32930320475333066864⟩, ⟨false, 32930320475333066864⟩⟩ ⟨⟨false, 379078587480790795⟩, ⟨false, 379078587480790795⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S05G1B0.highPanels))) = []))))))
    supTailN32To39S05G1B0_fin

private theorem supTailN32To39S05G1_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨31, 10⟩ ⟨7, 2⟩ ⟨19, 2⟩ ⟨1, 2⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5520673621509465812⟩ supTailN32To39S05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S05G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S05G1B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S05G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip05_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip05_head supTailN32To39Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S05G0, supTailN32To39S05G1] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN32To39S05G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN32To39Strip06_dbase :
    computeStripDBaseHi supTailN32To39Strip06.rhoLo supTailN32To39Strip06.rhoHi supTailN32To39Strip06.R
      supTailN32To39Strip06.bRhoHiHi supTailN32To39Strip06.bRhoLoHi supTailN32To39Strip06.sRhoLo = some ⟨false, 6014220625487950314⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip06_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S06G0_head :
    checkSupportHGroupHeader ⟨39, 10⟩ supTailN32To39S06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S06G0B0_bds :
    computeSubcellBounds ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ ⟨229418947, 500000000⟩ ⟨false, 6014220625487950314⟩
      ⟨25641, 100000⟩ ⟨1, 1⟩ supTailN32To39S06G0B0 =
      some (⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩, ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩, ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩, ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S06G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c
      ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨527, 2560⟩, [(⟨false, 27606379859142177⟩, ⟨false, 159355116958149490⟩), (⟨false, 27999225269238100⟩, ⟨false, 158114706000097998⟩), (⟨false, 28373548419414797⟩, ⟨false, 156895101750739449⟩), (⟨false, 28730006347968006⟩, ⟨false, 155695859555426811⟩), (⟨false, 29069236892231522⟩, ⟨false, 154516736130963715⟩), (⟨false, 29391829750533789⟩, ⟨false, 153357205189120110⟩), (⟨false, 29698370051625190⟩, ⟨false, 152216775646030864⟩), (⟨false, 29989432706363938⟩, ⟨false, 151095043274411994⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S06G0B0_low1 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c
      ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S06G0B0.lowPanels =
      [some ⟨⟨527, 2560⟩, ⟨8, 25⟩, [(⟨false, 33429324008875678⟩, ⟨false, 19382237497537601⟩), (⟨false, 32925675470209541⟩, ⟨false, 18457936905628409⟩), (⟨false, 32403207043234299⟩, ⟨false, 17580382194786037⟩), (⟨false, 31864763665094695⟩, ⟨false, 16747068822641524⟩), (⟨false, 31312963144881069⟩, ⟨false, 15955633779400908⟩), (⟨false, 30750206644662424⟩, ⟨false, 15203847208298076⟩), (⟨false, 30178680472553017⟩, ⟨false, 14489604541900972⟩), (⟨false, 29600402330593071⟩, ⟨false, 13810919121492141⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S06G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c
      ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S06G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨3039, 4096⟩, [⟨false, 29832808996960368⟩, ⟨false, 27887360771194042⟩, ⟨false, 26072875144966740⟩, ⟨false, 24380306731165517⟩, ⟨false, 22801248434633150⟩, ⟨false, 21327885580419800⟩, ⟨false, 19952953390822286⟩, ⟨false, 18669697563415374⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S06G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c
      ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S06G0B0.highPanels =
      [some ⟨⟨3039, 4096⟩, ⟨1023, 1024⟩, [⟨false, 17085913096806066⟩, ⟨false, 16705759865660471⟩, ⟨false, 16337324947854743⟩, ⟨false, 15980189388089142⟩, ⟨false, 15633950429345903⟩, ⟨false, 15298220856561611⟩, ⟨false, 14972628367716547⟩, ⟨false, 14656814971171581⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ ⟨229418947, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨25641, 100000⟩ ⟨1, 1⟩ supTailN32To39S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨527, 2560⟩, [(⟨false, 27606379859142177⟩, ⟨false, 159355116958149490⟩), (⟨false, 27999225269238100⟩, ⟨false, 158114706000097998⟩), (⟨false, 28373548419414797⟩, ⟨false, 156895101750739449⟩), (⟨false, 28730006347968006⟩, ⟨false, 155695859555426811⟩), (⟨false, 29069236892231522⟩, ⟨false, 154516736130963715⟩), (⟨false, 29391829750533789⟩, ⟨false, 153357205189120110⟩), (⟨false, 29698370051625190⟩, ⟨false, 152216775646030864⟩), (⟨false, 29989432706363938⟩, ⟨false, 151095043274411994⟩)]⟩,
      some ⟨⟨527, 2560⟩, ⟨8, 25⟩, [(⟨false, 33429324008875678⟩, ⟨false, 19382237497537601⟩), (⟨false, 32925675470209541⟩, ⟨false, 18457936905628409⟩), (⟨false, 32403207043234299⟩, ⟨false, 17580382194786037⟩), (⟨false, 31864763665094695⟩, ⟨false, 16747068822641524⟩), (⟨false, 31312963144881069⟩, ⟨false, 15955633779400908⟩), (⟨false, 30750206644662424⟩, ⟨false, 15203847208298076⟩), (⟨false, 30178680472553017⟩, ⟨false, 14489604541900972⟩), (⟨false, 29600402330593071⟩, ⟨false, 13810919121492141⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨3039, 4096⟩, [⟨false, 29832808996960368⟩, ⟨false, 27887360771194042⟩, ⟨false, 26072875144966740⟩, ⟨false, 24380306731165517⟩, ⟨false, 22801248434633150⟩, ⟨false, 21327885580419800⟩, ⟨false, 19952953390822286⟩, ⟨false, 18669697563415374⟩]⟩,
      some ⟨⟨3039, 4096⟩, ⟨1023, 1024⟩, [⟨false, 17085913096806066⟩, ⟨false, 16705759865660471⟩, ⟨false, 16337324947854743⟩, ⟨false, 15980189388089142⟩, ⟨false, 15633950429345903⟩, ⟨false, 15298220856561611⟩, ⟨false, 14972628367716547⟩, ⟨false, 14656814971171581⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S06G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ ⟨229418947, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6014220625487950314⟩ ⟨25641, 100000⟩ ⟨1, 1⟩ supTailN32To39S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S06G0B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S06G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S06G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S06G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 744194428455543355⟩, ⟨false, 744194428455543355⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S06G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S06G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S06G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ supTailN32To39S06G0B0.c ⟨⟨false, 5649315372573550183⟩, ⟨false, 5649315372573550183⟩⟩ ⟨⟨false, 40683290585849443502⟩, ⟨false, 40683290585849443502⟩⟩ ⟨⟨false, 480366915814559762⟩, ⟨false, 480366915814559762⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S06G0B0.highPanels))) = []))))))
    supTailN32To39S06G0B0_fin

private theorem supTailN32To39S06G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨7, 2⟩ ⟨39, 10⟩ ⟨103, 10⟩ ⟨229418947, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6014220625487950314⟩ supTailN32To39S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S06G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip06_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip06_head supTailN32To39Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S06G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip07_dbase :
    computeStripDBaseHi supTailN32To39Strip07.rhoLo supTailN32To39Strip07.rhoHi supTailN32To39Strip07.R
      supTailN32To39Strip07.bRhoHiHi supTailN32To39Strip07.bRhoLoHi supTailN32To39Strip07.sRhoLo = some ⟨false, 6511410089176397419⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip07_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip07 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S07G0_head :
    checkSupportHGroupHeader ⟨43, 10⟩ supTailN32To39S07G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S07G0B0_bds :
    computeSubcellBounds ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ ⟨211710923, 500000000⟩ ⟨false, 6511410089176397419⟩
      ⟨4651, 20000⟩ ⟨1, 1⟩ supTailN32To39S07G0B0 =
      some (⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩, ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩, ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩, ⟨⟨false, 822244786347034624⟩, ⟨false, 822244786347034624⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S07G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c
      ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 822244786347034624⟩, ⟨false, 822244786347034624⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 71549342905604902⟩, ⟨false, 192351217272637965⟩), (⟨false, 71635265953159505⟩, ⟨false, 190086553650586764⟩), (⟨false, 71676401264617610⟩, ⟨false, 187890818746756456⟩), (⟨false, 71676443065899732⟩, ⟨false, 185761143848247906⟩), (⟨false, 71638857796567216⟩, ⟨false, 183694815155630686⟩), (⟨false, 71566834838671050⟩, ⟨false, 181689115116178013⟩), (⟨false, 71467565091792029⟩, ⟨false, 179741539296726647⟩), (⟨false, 71346845923890884⟩, ⟨false, 177849706067734960⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S07G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c
      ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S07G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1697, 2048⟩, [⟨false, 44090066496273126⟩, ⟨false, 41742917181167090⟩, ⟨false, 39528659493082545⟩, ⟨false, 37439470113072906⟩, ⟨false, 35467998529272334⟩, ⟨false, 33607337908701220⟩, ⟨false, 31850997790790112⟩, ⟨false, 30192878487272850⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S07G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c
      ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S07G0B0.highPanels =
      [some ⟨⟨1697, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11235268795024821⟩, ⟨false, 11096662659962157⟩, ⟨false, 10960204485151935⟩, ⟨false, 10826620880995373⟩, ⟨false, 10695234009618529⟩, ⟨false, 10565907348484763⟩, ⟨false, 10438604170553194⟩, ⟨false, 10313288449364014⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ ⟨211710923, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4651, 20000⟩ ⟨1, 1⟩ supTailN32To39S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 71549342905604902⟩, ⟨false, 192351217272637965⟩), (⟨false, 71635265953159505⟩, ⟨false, 190086553650586764⟩), (⟨false, 71676401264617610⟩, ⟨false, 187890818746756456⟩), (⟨false, 71676443065899732⟩, ⟨false, 185761143848247906⟩), (⟨false, 71638857796567216⟩, ⟨false, 183694815155630686⟩), (⟨false, 71566834838671050⟩, ⟨false, 181689115116178013⟩), (⟨false, 71467565091792029⟩, ⟨false, 179741539296726647⟩), (⟨false, 71346845923890884⟩, ⟨false, 177849706067734960⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1697, 2048⟩, [⟨false, 44090066496273126⟩, ⟨false, 41742917181167090⟩, ⟨false, 39528659493082545⟩, ⟨false, 37439470113072906⟩, ⟨false, 35467998529272334⟩, ⟨false, 33607337908701220⟩, ⟨false, 31850997790790112⟩, ⟨false, 30192878487272850⟩]⟩,
      some ⟨⟨1697, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11235268795024821⟩, ⟨false, 11096662659962157⟩, ⟨false, 10960204485151935⟩, ⟨false, 10826620880995373⟩, ⟨false, 10695234009618529⟩, ⟨false, 10565907348484763⟩, ⟨false, 10438604170553194⟩, ⟨false, 10313288449364014⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S07G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ ⟨211710923, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6511410089176397419⟩ ⟨4651, 20000⟩ ⟨1, 1⟩ supTailN32To39S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S07G0B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 822244786347034624⟩, ⟨false, 822244786347034624⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S07G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S07G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 822244786347034624⟩, ⟨false, 822244786347034624⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S07G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S07G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S07G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ supTailN32To39S07G0B0.c ⟨⟨false, 6110483974416288973⟩, ⟨false, 6110483974416288973⟩⟩ ⟨⟨false, 49173394238685462541⟩, ⟨false, 49173394238685462541⟩⟩ ⟨⟨false, 586411551847521562⟩, ⟨false, 586411551847521562⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S07G0B0.highPanels))) = []))))))
    supTailN32To39S07G0B0_fin

private theorem supTailN32To39S07G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨39, 10⟩ ⟨43, 10⟩ ⟨111, 10⟩ ⟨211710923, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6511410089176397419⟩ supTailN32To39S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S07G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S07G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip07_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip07_head supTailN32To39Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S07G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN32To39Strip08_dbase :
    computeStripDBaseHi supTailN32To39Strip08.rhoLo supTailN32To39Strip08.rhoHi supTailN32To39Strip08.R
      supTailN32To39Strip08.bRhoHiHi supTailN32To39Strip08.bRhoLoHi supTailN32To39Strip08.sRhoLo = some ⟨false, 7011506890177129682⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39Strip08_head :
    checkSupportStripHeader [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip08 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S08G0_head :
    checkSupportHGroupHeader ⟨47, 10⟩ supTailN32To39S08G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S08G0B0_bds :
    computeSubcellBounds ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ ⟨39271763, 100000000⟩ ⟨false, 7011506890177129682⟩
      ⟨5319, 25000⟩ ⟨1, 1⟩ supTailN32To39S08G0B0 =
      some (⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩, ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩, ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩, ⟨⟨false, 899963631962649586⟩, ⟨false, 899963631962649586⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S08G0B0_low0 :
    evalSupportLowChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c
      ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 899963631962649586⟩, ⟨false, 899963631962649586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 77580528217926622⟩, ⟨false, 203239429864855472⟩), (⟨false, 77847387780177897⟩, ⟨false, 200925756002731944⟩), (⟨false, 78063405445154196⟩, ⟨false, 198679239771319567⟩), (⟨false, 78232292146506480⟩, ⟨false, 196497194859005587⟩), (⟨false, 78357528833012287⟩, ⟨false, 194377060619467067⟩), (⟨false, 78442380217379616⟩, ⟨false, 192316395642484569⟩), (⟨false, 78489907712729704⟩, ⟨false, 190312932917723657⟩), (⟨false, 78502981908087954⟩, ⟨false, 188364484185901911⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S08G0B0_high0 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c
      ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN32To39S08G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1693, 2048⟩, [⟨false, 53721424399668237⟩, ⟨false, 51197984012535340⟩, ⟨false, 48799805956087709⟩, ⟨false, 46520447367762480⟩, ⟨false, 44353804793142108⟩, ⟨false, 42294095995830951⟩, ⟨false, 40335842755165817⟩, ⟨false, 38473854597539941⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S08G0B0_high1 :
    evalSupportHighChunk16 [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c
      ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN32To39S08G0B0.highPanels =
      [some ⟨⟨1693, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12324762995073035⟩, ⟨false, 12197101933633048⟩, ⟨false, 12071114287811344⟩, ⟨false, 11946775703327742⟩, ⟨false, 11824062199999304⟩, ⟨false, 11702950165817580⟩, ⟨false, 11583416351121300⟩, ⟨false, 11465574569447094⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN32To39S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ ⟨39271763, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5319, 25000⟩ ⟨1, 1⟩ supTailN32To39S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 77580528217926622⟩, ⟨false, 203239429864855472⟩), (⟨false, 77847387780177897⟩, ⟨false, 200925756002731944⟩), (⟨false, 78063405445154196⟩, ⟨false, 198679239771319567⟩), (⟨false, 78232292146506480⟩, ⟨false, 196497194859005587⟩), (⟨false, 78357528833012287⟩, ⟨false, 194377060619467067⟩), (⟨false, 78442380217379616⟩, ⟨false, 192316395642484569⟩), (⟨false, 78489907712729704⟩, ⟨false, 190312932917723657⟩), (⟨false, 78502981908087954⟩, ⟨false, 188364484185901911⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1693, 2048⟩, [⟨false, 53721424399668237⟩, ⟨false, 51197984012535340⟩, ⟨false, 48799805956087709⟩, ⟨false, 46520447367762480⟩, ⟨false, 44353804793142108⟩, ⟨false, 42294095995830951⟩, ⟨false, 40335842755165817⟩, ⟨false, 38473854597539941⟩]⟩,
      some ⟨⟨1693, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12324762995073035⟩, ⟨false, 12197101933633048⟩, ⟨false, 12071114287811344⟩, ⟨false, 11946775703327742⟩, ⟨false, 11824062199999304⟩, ⟨false, 11702950165817580⟩, ⟨false, 11583416351121300⟩, ⟨false, 11465574569447094⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN32To39S08G0B0_ok :
    checkSupportSubcellSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ ⟨39271763, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7011506890177129682⟩ ⟨5319, 25000⟩ ⟨1, 1⟩ supTailN32To39S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN32To39S08G0B0_bds supTailN32To39Sl01_a0_eq supTailN32To39Sl01_endN_eq supTailN32To39Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 899963631962649586⟩, ⟨false, 899963631962649586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S08G0B0.lowPanels)) (congrArg₂ List.append supTailN32To39S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 899963631962649586⟩, ⟨false, 899963631962649586⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN32To39S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN32To39S08G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN32To39S08G0B0.highPanels)) (congrArg₂ List.append supTailN32To39S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ supTailN32To39S08G0B0.c ⟨⟨false, 6571652576259027764⟩, ⟨false, 6571652576259027764⟩⟩ ⟨⟨false, 58400773928156363344⟩, ⟨false, 58400773928156363344⟩⟩ ⟨⟨false, 702506229278458852⟩, ⟨false, 702506229278458852⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN32To39S08G0B0.highPanels))) = []))))))
    supTailN32To39S08G0B0_fin

private theorem supTailN32To39S08G0_ok :
    checkSupportHGroupSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨43, 10⟩ ⟨47, 10⟩ ⟨119, 10⟩ ⟨39271763, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7011506890177129682⟩ supTailN32To39S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN32To39S08G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN32To39S08G0B0] at hsc
  cases hsc with
  | head => exact supTailN32To39S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN32To39Strip08_ok :
    checkSupportStripSpec [32, 33, 34, 35, 36, 37, 38, 39] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN32To39Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN32To39Strip08_head supTailN32To39Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN32To39S08G0] at hgrp
  cases hgrp with
  | head => exact supTailN32To39S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
