module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN25To31Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN25To31Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip00_dbase :
    computeStripDBaseHi supTailN25To31Strip00.rhoLo supTailN25To31Strip00.rhoHi supTailN25To31Strip00.R
      supTailN25To31Strip00.bRhoHiHi supTailN25To31Strip00.bRhoLoHi supTailN25To31Strip00.sRhoLo = some ⟨false, 3712048992874428115⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip00_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S00G0_head :
    checkSupportHGroupHeader ⟨663, 320⟩ supTailN25To31S00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S00G0B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩ ⟨false, 3712048992874428115⟩
      ⟨9653, 20000⟩ ⟨29653, 40000⟩ supTailN25To31S00G0B0 =
      some (⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩, ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩, ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩, ⟨⟨false, 373511325787239185⟩, ⟨false, 373511325787239185⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c
      ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 373511325787239185⟩, ⟨false, 373511325787239185⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1, 4⟩, [(⟨false, 37201796059064986⟩, ⟨false, 119755488589378932⟩), (⟨false, 36826079380675216⟩, ⟨false, 117671727130757564⟩), (⟨false, 36454604650934074⟩, ⟨false, 115689830820086610⟩), (⟨false, 36092394275799214⟩, ⟨false, 113801610590839179⟩), (⟨false, 35734365318143009⟩, ⟨false, 112000496401338015⟩), (⟨false, 35382831309618322⟩, ⟨false, 110280488096587742⟩), (⟨false, 35039342100626629⟩, ⟨false, 108636147879136164⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c
      ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S00G0B0.highPanels =
      [some ⟨⟨1, 4⟩, ⟨6349, 8192⟩, [⟨false, 5712807519909546⟩, ⟨false, 5134350028384004⟩, ⟨false, 4631130353542693⟩, ⟨false, 4191501715872269⟩, ⟨false, 3805819474530693⟩, ⟨false, 3466071790787761⟩, ⟨false, 3165582424144768⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c
      ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S00G0B0.highPanels =
      [some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9101470545536518⟩, ⟨false, 8814970720002874⟩, ⟨false, 8545788511021452⟩, ⟨false, 8292670040574125⟩, ⟨false, 8054464718613836⟩, ⟨false, 7830116101704166⟩, ⟨false, 7618653596768372⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨9653, 20000⟩ ⟨29653, 40000⟩ supTailN25To31S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 4⟩, [(⟨false, 37201796059064986⟩, ⟨false, 119755488589378932⟩), (⟨false, 36826079380675216⟩, ⟨false, 117671727130757564⟩), (⟨false, 36454604650934074⟩, ⟨false, 115689830820086610⟩), (⟨false, 36092394275799214⟩, ⟨false, 113801610590839179⟩), (⟨false, 35734365318143009⟩, ⟨false, 112000496401338015⟩), (⟨false, 35382831309618322⟩, ⟨false, 110280488096587742⟩), (⟨false, 35039342100626629⟩, ⟨false, 108636147879136164⟩)]⟩]
      [some ⟨⟨1, 4⟩, ⟨6349, 8192⟩, [⟨false, 5712807519909546⟩, ⟨false, 5134350028384004⟩, ⟨false, 4631130353542693⟩, ⟨false, 4191501715872269⟩, ⟨false, 3805819474530693⟩, ⟨false, 3466071790787761⟩, ⟨false, 3165582424144768⟩]⟩,
      some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9101470545536518⟩, ⟨false, 8814970720002874⟩, ⟨false, 8545788511021452⟩, ⟨false, 8292670040574125⟩, ⟨false, 8054464718613836⟩, ⟨false, 7830116101704166⟩, ⟨false, 7618653596768372⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S00G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3712048992874428115⟩ ⟨9653, 20000⟩ ⟨29653, 40000⟩ supTailN25To31S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S00G0B0_bds supTailN25To31Sl00_a0_eq supTailN25To31Sl00_endN_eq supTailN25To31Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 373511325787239185⟩, ⟨false, 373511325787239185⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S00G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 373511325787239185⟩, ⟨false, 373511325787239185⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S00G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S00G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G0B0.c ⟨⟨false, 3243398776759981914⟩, ⟨false, 3243398776759981914⟩⟩ ⟨⟨false, 10254235801070846339⟩, ⟨false, 10254235801070846339⟩⟩ ⟨⟨false, 121006252319766645⟩, ⟨false, 121006252319766645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S00G0B0.highPanels))) = []))))))
    supTailN25To31S00G0B0_fin

private theorem supTailN25To31S00G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3712048992874428115⟩ supTailN25To31S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S00G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S00G1_head :
    checkSupportHGroupHeader ⟨663, 320⟩ supTailN25To31S00G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S00G1B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩ ⟨false, 3712048992874428115⟩
      ⟨29653, 40000⟩ ⟨1, 1⟩ supTailN25To31S00G1B0 =
      some (⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩, ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩, ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩, ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4463, 51200⟩, [(⟨false, 4444064549864977⟩, ⟨false, 84204074146398751⟩), (⟨false, 4581129633775165⟩, ⟨false, 83816159108927554⟩), (⟨false, 4715520580985486⟩, ⟨false, 83431645813191246⟩), (⟨false, 4847280531924866⟩, ⟨false, 83050497905723449⟩), (⟨false, 4976453818817522⟩, ⟨false, 82672679460734767⟩), (⟨false, 5103084147583736⟩, ⟨false, 82298154974787753⟩), (⟨false, 5227218760238716⟩, ⟨false, 81926928043537729⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S00G1B0.lowPanels =
      [some ⟨⟨4463, 51200⟩, ⟨439, 2048⟩, [(⟨false, 22578576754474120⟩, ⟨false, 43482018795680288⟩), (⟨false, 22390932169795136⟩, ⟨false, 41894728848757392⟩), (⟨false, 22181304633986238⟩, ⟨false, 40379738033207355⟩), (⟨false, 21952665483310418⟩, ⟨false, 38933100946384825⟩), (⟨false, 21707685133396310⟩, ⟨false, 37551116916589185⟩), (⟨false, 21448783946439570⟩, ⟨false, 36230313276819573⟩), (⟨false, 21178119686768253⟩, ⟨false, 34967430051620080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_low2 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN25To31S00G1B0.lowPanels =
      [some ⟨⟨439, 2048⟩, ⟨27, 100⟩, [(⟨false, 6161542033974500⟩, ⟨false, 2670741291217593⟩), (⟨false, 5741174432570243⟩, ⟨false, 2382208286322050⟩), (⟨false, 5342342564914345⟩, ⟨false, 2125321122892635⟩), (⟨false, 4965123301440888⟩, ⟨false, 1896555141668088⟩), (⟨false, 4609357065201909⟩, ⟨false, 1692784345079583⟩), (⟨false, 4274655420263568⟩, ⟨false, 1511235617877043⟩), (⟨false, 3960502706665444⟩, ⟨false, 1349448282277253⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S00G1B0.highPanels =
      [some ⟨⟨27, 100⟩, ⟨13161, 25600⟩, [⟨false, 2951961710902469⟩, ⟨false, 2523527203596715⟩, ⟨false, 2159573818819146⟩, ⟨false, 1850007657883666⟩, ⟨false, 1586380550902560⟩, ⟨false, 1361610765837240⟩, ⟨false, 1169752927304986⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S00G1B0.highPanels =
      [some ⟨⟨13161, 25600⟩, ⟨13827, 16384⟩, [⟨false, 3454421205911805⟩, ⟨false, 3122435341441103⟩, ⟨false, 2828211074405816⟩, ⟨false, 2566666696335952⟩, ⟨false, 2333509299676992⟩, ⟨false, 2125098632870174⟩, ⟨false, 1938336227486323⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_high2 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c
      ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN25To31S00G1B0.highPanels =
      [some ⟨⟨13827, 16384⟩, ⟨1023, 1024⟩, [⟨false, 7435770830800102⟩, ⟨false, 7269015530267475⟩, ⟨false, 7107579457586858⟩, ⟨false, 6951263459072398⟩, ⟨false, 6800093632812070⟩, ⟨false, 6653807792828643⟩, ⟨false, 6512101509955488⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨29653, 40000⟩ ⟨1, 1⟩ supTailN25To31S00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4463, 51200⟩, [(⟨false, 4444064549864977⟩, ⟨false, 84204074146398751⟩), (⟨false, 4581129633775165⟩, ⟨false, 83816159108927554⟩), (⟨false, 4715520580985486⟩, ⟨false, 83431645813191246⟩), (⟨false, 4847280531924866⟩, ⟨false, 83050497905723449⟩), (⟨false, 4976453818817522⟩, ⟨false, 82672679460734767⟩), (⟨false, 5103084147583736⟩, ⟨false, 82298154974787753⟩), (⟨false, 5227218760238716⟩, ⟨false, 81926928043537729⟩)]⟩,
      some ⟨⟨4463, 51200⟩, ⟨439, 2048⟩, [(⟨false, 22578576754474120⟩, ⟨false, 43482018795680288⟩), (⟨false, 22390932169795136⟩, ⟨false, 41894728848757392⟩), (⟨false, 22181304633986238⟩, ⟨false, 40379738033207355⟩), (⟨false, 21952665483310418⟩, ⟨false, 38933100946384825⟩), (⟨false, 21707685133396310⟩, ⟨false, 37551116916589185⟩), (⟨false, 21448783946439570⟩, ⟨false, 36230313276819573⟩), (⟨false, 21178119686768253⟩, ⟨false, 34967430051620080⟩)]⟩,
      some ⟨⟨439, 2048⟩, ⟨27, 100⟩, [(⟨false, 6161542033974500⟩, ⟨false, 2670741291217593⟩), (⟨false, 5741174432570243⟩, ⟨false, 2382208286322050⟩), (⟨false, 5342342564914345⟩, ⟨false, 2125321122892635⟩), (⟨false, 4965123301440888⟩, ⟨false, 1896555141668088⟩), (⟨false, 4609357065201909⟩, ⟨false, 1692784345079583⟩), (⟨false, 4274655420263568⟩, ⟨false, 1511235617877043⟩), (⟨false, 3960502706665444⟩, ⟨false, 1349448282277253⟩)]⟩]
      [some ⟨⟨27, 100⟩, ⟨13161, 25600⟩, [⟨false, 2951961710902469⟩, ⟨false, 2523527203596715⟩, ⟨false, 2159573818819146⟩, ⟨false, 1850007657883666⟩, ⟨false, 1586380550902560⟩, ⟨false, 1361610765837240⟩, ⟨false, 1169752927304986⟩]⟩,
      some ⟨⟨13161, 25600⟩, ⟨13827, 16384⟩, [⟨false, 3454421205911805⟩, ⟨false, 3122435341441103⟩, ⟨false, 2828211074405816⟩, ⟨false, 2566666696335952⟩, ⟨false, 2333509299676992⟩, ⟨false, 2125098632870174⟩, ⟨false, 1938336227486323⟩]⟩,
      some ⟨⟨13827, 16384⟩, ⟨1023, 1024⟩, [⟨false, 7435770830800102⟩, ⟨false, 7269015530267475⟩, ⟨false, 7107579457586858⟩, ⟨false, 6951263459072398⟩, ⟨false, 6800093632812070⟩, ⟨false, 6653807792828643⟩, ⟨false, 6512101509955488⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S00G1B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3712048992874428115⟩ ⟨29653, 40000⟩ ⟨1, 1⟩ supTailN25To31S00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S00G1B0_bds supTailN25To31Sl00_a0_eq supTailN25To31Sl00_endN_eq supTailN25To31Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S00G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S00G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_low1 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN25To31S00G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 371761484329289077⟩, ⟨false, 371761484329289077⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN25To31S00G1B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S00G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S00G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_high1 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN25To31S00G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S00G1B0_high2 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ supTailN25To31S00G1B0.c ⟨⟨false, 3541630746964158055⟩, ⟨false, 3541630746964158055⟩⟩ ⟨⟨false, 11260115058837839581⟩, ⟨false, 11260115058837839581⟩⟩ ⟨⟨false, 119875117844944277⟩, ⟨false, 119875117844944277⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN25To31S00G1B0.highPanels))) = []))))))))
    supTailN25To31S00G1B0_fin

private theorem supTailN25To31S00G1_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨19, 10⟩ ⟨663, 320⟩ ⟨1063, 160⟩ ⟨717107423, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3712048992874428115⟩ supTailN25To31S00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S00G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S00G1B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S00G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip00_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip00_head supTailN25To31Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S00G0, supTailN25To31S00G1] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN25To31S00G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN25To31Strip01_dbase :
    computeStripDBaseHi supTailN25To31Strip01.rhoLo supTailN25To31Strip01.rhoHi supTailN25To31Strip01.R
      supTailN25To31Strip01.bRhoHiHi supTailN25To31Strip01.bRhoLoHi supTailN25To31Strip01.sRhoLo = some ⟨false, 3913588440196478738⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip01_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S01G0_head :
    checkSupportHGroupHeader ⟨359, 160⟩ supTailN25To31S01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S01G0B0_bds :
    computeSubcellBounds ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ ⟨341642623, 500000000⟩ ⟨false, 3913588440196478738⟩
      ⟨5571, 12500⟩ ⟨1, 1⟩ supTailN25To31S01G0B0 =
      some (⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩, ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩, ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩, ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S01G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c
      ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1369, 6400⟩, [(⟨false, 29244528550769755⟩, ⟨false, 132791145655297963⟩), (⟨false, 29303673919906557⟩, ⟨false, 130827724911720996⟩), (⟨false, 29333189799620151⟩, ⟨false, 128934862355554371⟩), (⟨false, 29336096865845826⟩, ⟨false, 127109119685772559⟩), (⟨false, 29315153236643937⟩, ⟨false, 125347255796638874⟩), (⟨false, 29272879009426229⟩, ⟨false, 123646425983808732⟩), (⟨false, 29211576398436339⟩, ⟨false, 122003789562329597⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S01G0B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c
      ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S01G0B0.lowPanels =
      [some ⟨⟨1369, 6400⟩, ⟨7, 25⟩, [(⟨false, 9174092695816967⟩, ⟨false, 3840154019514420⟩), (⟨false, 8646599279040275⟩, ⟨false, 3454502761445464⟩), (⟨false, 8141088880239499⟩, ⟨false, 3108422837208039⟩), (⟨false, 7658399188813911⟩, ⟨false, 2797765369669324⟩), (⟨false, 7198976316042327⟩, ⟨false, 2518825795034363⟩), (⟨false, 6763154543467832⟩, ⟨false, 2268295298266517⟩), (⟨false, 6350916287885234⟩, ⟨false, 2043217660035289⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S01G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c
      ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S01G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨2997, 4096⟩, [⟨false, 6033484038720271⟩, ⟨false, 5273277546370412⟩, ⟨false, 4619013660790688⟩, ⟨false, 4054888939355144⟩, ⟨false, 3567570649799540⟩, ⟨false, 3145796752786481⟩, ⟨false, 2780042488362380⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S01G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c
      ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S01G0B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 12183587351664078⟩, ⟨false, 11761576752145075⟩, ⟨false, 11364737067505187⟩, ⟨false, 10991214145317444⟩, ⟨false, 10640634318780401⟩, ⟨false, 10311191703139854⟩, ⟨false, 10000508355540079⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ ⟨341642623, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5571, 12500⟩ ⟨1, 1⟩ supTailN25To31S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1369, 6400⟩, [(⟨false, 29244528550769755⟩, ⟨false, 132791145655297963⟩), (⟨false, 29303673919906557⟩, ⟨false, 130827724911720996⟩), (⟨false, 29333189799620151⟩, ⟨false, 128934862355554371⟩), (⟨false, 29336096865845826⟩, ⟨false, 127109119685772559⟩), (⟨false, 29315153236643937⟩, ⟨false, 125347255796638874⟩), (⟨false, 29272879009426229⟩, ⟨false, 123646425983808732⟩), (⟨false, 29211576398436339⟩, ⟨false, 122003789562329597⟩)]⟩,
      some ⟨⟨1369, 6400⟩, ⟨7, 25⟩, [(⟨false, 9174092695816967⟩, ⟨false, 3840154019514420⟩), (⟨false, 8646599279040275⟩, ⟨false, 3454502761445464⟩), (⟨false, 8141088880239499⟩, ⟨false, 3108422837208039⟩), (⟨false, 7658399188813911⟩, ⟨false, 2797765369669324⟩), (⟨false, 7198976316042327⟩, ⟨false, 2518825795034363⟩), (⟨false, 6763154543467832⟩, ⟨false, 2268295298266517⟩), (⟨false, 6350916287885234⟩, ⟨false, 2043217660035289⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨2997, 4096⟩, [⟨false, 6033484038720271⟩, ⟨false, 5273277546370412⟩, ⟨false, 4619013660790688⟩, ⟨false, 4054888939355144⟩, ⟨false, 3567570649799540⟩, ⟨false, 3145796752786481⟩, ⟨false, 2780042488362380⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 12183587351664078⟩, ⟨false, 11761576752145075⟩, ⟨false, 11364737067505187⟩, ⟨false, 10991214145317444⟩, ⟨false, 10640634318780401⟩, ⟨false, 10311191703139854⟩, ⟨false, 10000508355540079⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S01G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ ⟨341642623, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3913588440196478738⟩ ⟨5571, 12500⟩ ⟨1, 1⟩ supTailN25To31S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S01G0B0_bds supTailN25To31Sl00_a0_eq supTailN25To31Sl00_endN_eq supTailN25To31Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S01G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S01G0B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S01G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S01G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 410666661226665787⟩, ⟨false, 410666661226665787⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S01G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S01G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S01G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ supTailN25To31S01G0B0.c ⟨⟨false, 3739789130568459879⟩, ⟨false, 3739789130568459879⟩⟩ ⟨⟨false, 13371417210318436716⟩, ⟨false, 13371417210318436716⟩⟩ ⟨⟨false, 146278047524637630⟩, ⟨false, 146278047524637630⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S01G0B0.highPanels))) = []))))))
    supTailN25To31S01G0B0_fin

private theorem supTailN25To31S01G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨663, 320⟩ ⟨359, 160⟩ ⟨559, 80⟩ ⟨341642623, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3913588440196478738⟩ supTailN25To31S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S01G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip01_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip01_head supTailN25To31Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S01G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S01G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN25To31Strip02_dbase :
    computeStripDBaseHi supTailN25To31Strip02.rhoLo supTailN25To31Strip02.rhoHi supTailN25To31Strip02.R
      supTailN25To31Strip02.bRhoHiHi supTailN25To31Strip02.bRhoLoHi supTailN25To31Strip02.sRhoLo = some ⟨false, 4117133333359205455⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip02_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S02G0_head :
    checkSupportHGroupHeader ⟨773, 320⟩ supTailN25To31S02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S02G0B0_bds :
    computeSubcellBounds ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ ⟨3259877, 5000000⟩ ⟨false, 4117133333359205455⟩
      ⟨41397, 100000⟩ ⟨1, 1⟩ supTailN25To31S02G0B0 =
      some (⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩, ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩, ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩, ⟨⟨false, 446944949839756119⟩, ⟨false, 446944949839756119⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S02G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c
      ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 446944949839756119⟩, ⟨false, 446944949839756119⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 42599447297337141⟩, ⟨false, 143255822865313753⟩), (⟨false, 42223014975328751⟩, ⟨false, 140858267419432040⟩), (⟨false, 41825023309550874⟩, ⟨false, 138568368900268853⟩), (⟨false, 41410215944713030⟩, ⟨false, 136379123062071642⟩), (⟨false, 40982656958366629⟩, ⟨false, 134284082439449262⟩), (⟨false, 40545842999907085⟩, ⟨false, 132277293717418170⟩), (⟨false, 40102808484506965⟩, ⟨false, 130353261560578013⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S02G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c
      ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S02G0B0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3003, 4096⟩, [⟨false, 9744926947939527⟩, ⟨false, 8632361725668979⟩, ⟨false, 7659578485694197⟩, ⟨false, 6807825749968444⟩, ⟨false, 6060986027208662⟩, ⟨false, 5405192761423228⟩, ⟨false, 4828504556345040⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S02G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c
      ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S02G0B0.highPanels =
      [some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13181248725156856⟩, ⟨false, 12736730861086105⟩, ⟨false, 12317004668808047⟩, ⟨false, 11920388163463446⟩, ⟨false, 11545326359081512⟩, ⟨false, 11190381035860802⟩, ⟨false, 10854221366942617⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ ⟨3259877, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨41397, 100000⟩ ⟨1, 1⟩ supTailN25To31S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 25⟩, [(⟨false, 42599447297337141⟩, ⟨false, 143255822865313753⟩), (⟨false, 42223014975328751⟩, ⟨false, 140858267419432040⟩), (⟨false, 41825023309550874⟩, ⟨false, 138568368900268853⟩), (⟨false, 41410215944713030⟩, ⟨false, 136379123062071642⟩), (⟨false, 40982656958366629⟩, ⟨false, 134284082439449262⟩), (⟨false, 40545842999907085⟩, ⟨false, 132277293717418170⟩), (⟨false, 40102808484506965⟩, ⟨false, 130353261560578013⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3003, 4096⟩, [⟨false, 9744926947939527⟩, ⟨false, 8632361725668979⟩, ⟨false, 7659578485694197⟩, ⟨false, 6807825749968444⟩, ⟨false, 6060986027208662⟩, ⟨false, 5405192761423228⟩, ⟨false, 4828504556345040⟩]⟩,
      some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13181248725156856⟩, ⟨false, 12736730861086105⟩, ⟨false, 12317004668808047⟩, ⟨false, 11920388163463446⟩, ⟨false, 11545326359081512⟩, ⟨false, 11190381035860802⟩, ⟨false, 10854221366942617⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S02G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ ⟨3259877, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4117133333359205455⟩ ⟨41397, 100000⟩ ⟨1, 1⟩ supTailN25To31S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S02G0B0_bds supTailN25To31Sl00_a0_eq supTailN25To31Sl00_endN_eq supTailN25To31Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 446944949839756119⟩, ⟨false, 446944949839756119⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S02G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S02G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 446944949839756119⟩, ⟨false, 446944949839756119⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S02G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S02G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S02G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ supTailN25To31S02G0B0.c ⟨⟨false, 3937947514172761703⟩, ⟨false, 3937947514172761703⟩⟩ ⟨⟨false, 15618546712668563600⟩, ⟨false, 15618546712668563600⟩⟩ ⟨⟨false, 173263997062299031⟩, ⟨false, 173263997062299031⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S02G0B0.highPanels))) = []))))))
    supTailN25To31S02G0B0_fin

private theorem supTailN25To31S02G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨359, 160⟩ ⟨773, 320⟩ ⟨1173, 160⟩ ⟨3259877, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4117133333359205455⟩ supTailN25To31S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S02G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip02_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip02_head supTailN25To31Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S02G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN25To31Strip03_dbase :
    computeStripDBaseHi supTailN25To31Strip03.rhoLo supTailN25To31Strip03.rhoHi supTailN25To31Strip03.R
      supTailN25To31Strip03.bRhoHiHi supTailN25To31Strip03.bRhoLoHi supTailN25To31Strip03.sRhoLo = some ⟨false, 4322414698415850023⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip03_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S03G0_head :
    checkSupportHGroupHeader ⟨207, 80⟩ supTailN25To31S03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S03G0B0_bds :
    computeSubcellBounds ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ ⟨38935193, 62500000⟩ ⟨false, 4322414698415850023⟩
      ⟨38647, 100000⟩ ⟨1, 1⟩ supTailN25To31S03G0B0 =
      some (⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩, ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩, ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩, ⟨⟨false, 482572341249047934⟩, ⟨false, 482572341249047934⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S03G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c
      ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 482572341249047934⟩, ⟨false, 482572341249047934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 47249481737544985⟩, ⟨false, 150719830082726086⟩), (⟨false, 46918728946389413⟩, ⟨false, 148235819403880286⟩), (⟨false, 46558727260532508⟩, ⟨false, 145861348922895873⟩), (⟨false, 46174799362288906⟩, ⟨false, 143589474737070935⟩), (⟨false, 45771646122821716⟩, ⟨false, 141413781956013976⟩), (⟨false, 45353359993586649⟩, ⟨false, 139328342218005112⟩), (⟨false, 44923482650847393⟩, ⟨false, 137327673713611574⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S03G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c
      ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S03G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨6389, 8192⟩, [⟨false, 14389014887777948⟩, ⟨false, 12895351227435646⟩, ⟨false, 11572226025648253⟩, ⟨false, 10398916217901197⟩, ⟨false, 9357330093136366⟩, ⟨false, 8431661576694662⟩, ⟨false, 7608091224420729⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S03G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c
      ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S03G0B0.highPanels =
      [some ⟨⟨6389, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12009397112259326⟩, ⟨false, 11672861069450650⟩, ⟨false, 11350608811875114⟩, ⟨false, 11041927575962494⟩, ⟨false, 10746143291004435⟩, ⟨false, 10462618371459940⟩, ⟨false, 10190749639187977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ ⟨38935193, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨38647, 100000⟩ ⟨1, 1⟩ supTailN25To31S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 47249481737544985⟩, ⟨false, 150719830082726086⟩), (⟨false, 46918728946389413⟩, ⟨false, 148235819403880286⟩), (⟨false, 46558727260532508⟩, ⟨false, 145861348922895873⟩), (⟨false, 46174799362288906⟩, ⟨false, 143589474737070935⟩), (⟨false, 45771646122821716⟩, ⟨false, 141413781956013976⟩), (⟨false, 45353359993586649⟩, ⟨false, 139328342218005112⟩), (⟨false, 44923482650847393⟩, ⟨false, 137327673713611574⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨6389, 8192⟩, [⟨false, 14389014887777948⟩, ⟨false, 12895351227435646⟩, ⟨false, 11572226025648253⟩, ⟨false, 10398916217901197⟩, ⟨false, 9357330093136366⟩, ⟨false, 8431661576694662⟩, ⟨false, 7608091224420729⟩]⟩,
      some ⟨⟨6389, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12009397112259326⟩, ⟨false, 11672861069450650⟩, ⟨false, 11350608811875114⟩, ⟨false, 11041927575962494⟩, ⟨false, 10746143291004435⟩, ⟨false, 10462618371459940⟩, ⟨false, 10190749639187977⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S03G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ ⟨38935193, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4322414698415850023⟩ ⟨38647, 100000⟩ ⟨1, 1⟩ supTailN25To31S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S03G0B0_bds supTailN25To31Sl00_a0_eq supTailN25To31Sl00_endN_eq supTailN25To31Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 482572341249047934⟩, ⟨false, 482572341249047934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S03G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S03G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 482572341249047934⟩, ⟨false, 482572341249047934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S03G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S03G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S03G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ supTailN25To31S03G0B0.c ⟨⟨false, 4136105897777063527⟩, ⟨false, 4136105897777063527⟩⟩ ⟨⟨false, 18001554849333664059⟩, ⟨false, 18001554849333664059⟩⟩ ⟨⟨false, 201987788074088946⟩, ⟨false, 201987788074088946⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S03G0B0.highPanels))) = []))))))
    supTailN25To31S03G0B0_fin

private theorem supTailN25To31S03G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨773, 320⟩ ⟨207, 80⟩ ⟨307, 40⟩ ⟨38935193, 62500000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4322414698415850023⟩ supTailN25To31S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S03G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip03_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip03_head supTailN25To31Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S03G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
