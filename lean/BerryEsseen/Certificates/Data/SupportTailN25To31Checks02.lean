module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN25To31Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN25To31Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip06_dbase :
    computeStripDBaseHi supTailN25To31Strip06.rhoLo supTailN25To31Strip06.rhoHi supTailN25To31Strip06.R
      supTailN25To31Strip06.bRhoHiHi supTailN25To31Strip06.bRhoLoHi supTailN25To31Strip06.sRhoLo = some ⟨false, 5645148409572965042⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip06_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S06G0_head :
    checkSupportHGroupHeader ⟨579, 160⟩ supTailN25To31S06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S06G0B0_bds :
    computeSubcellBounds ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩ ⟨false, 5645148409572965042⟩
      ⟨27633, 100000⟩ ⟨127633, 200000⟩ supTailN25To31S06G0B0 =
      some (⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩, ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩, ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩, ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c
      ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 72202664757870332⟩, ⟨false, 174926937621224299⟩), (⟨false, 72423641532874471⟩, ⟨false, 172251811136526884⟩), (⟨false, 72581876618942922⟩, ⟨false, 169682616341688401⟩), (⟨false, 72684589051492558⟩, ⟨false, 167213417848218340⟩), (⟨false, 72744685217495766⟩, ⟨false, 164838768860460252⟩), (⟨false, 72769233610977154⟩, ⟨false, 162553573330419886⟩), (⟨false, 72757506335406011⟩, ⟨false, 160353061084014989⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c
      ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S06G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1689, 2048⟩, [⟨false, 34823702215916494⟩, ⟨false, 32126721326786988⟩, ⟨false, 29657075828050480⟩, ⟨false, 27394535084903796⟩, ⟨false, 25320736152722155⟩, ⟨false, 23419006632469018⟩, ⟨false, 21674204687350850⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c
      ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S06G0B0.highPanels =
      [some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11353613036006378⟩, ⟨false, 11164815789246313⟩, ⟨false, 10980289095535886⟩, ⟨false, 10799921672245759⟩, ⟨false, 10623605345840218⟩, ⟨false, 10451234961806481⟩, ⟨false, 10283375890906224⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨27633, 100000⟩ ⟨127633, 200000⟩ supTailN25To31S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 72202664757870332⟩, ⟨false, 174926937621224299⟩), (⟨false, 72423641532874471⟩, ⟨false, 172251811136526884⟩), (⟨false, 72581876618942922⟩, ⟨false, 169682616341688401⟩), (⟨false, 72684589051492558⟩, ⟨false, 167213417848218340⟩), (⟨false, 72744685217495766⟩, ⟨false, 164838768860460252⟩), (⟨false, 72769233610977154⟩, ⟨false, 162553573330419886⟩), (⟨false, 72757506335406011⟩, ⟨false, 160353061084014989⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1689, 2048⟩, [⟨false, 34823702215916494⟩, ⟨false, 32126721326786988⟩, ⟨false, 29657075828050480⟩, ⟨false, 27394535084903796⟩, ⟨false, 25320736152722155⟩, ⟨false, 23419006632469018⟩, ⟨false, 21674204687350850⟩]⟩,
      some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11353613036006378⟩, ⟨false, 11164815789246313⟩, ⟨false, 10980289095535886⟩, ⟨false, 10799921672245759⟩, ⟨false, 10623605345840218⟩, ⟨false, 10451234961806481⟩, ⟨false, 10283375890906224⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S06G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5645148409572965042⟩ ⟨27633, 100000⟩ ⟨127633, 200000⟩ supTailN25To31S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S06G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S06G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S06G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S06G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S06G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S06G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G0B0.c ⟨⟨false, 4907888846783455996⟩, ⟨false, 4907888846783455996⟩⟩ ⟨⟨false, 33046377269529749155⟩, ⟨false, 33046377269529749155⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S06G0B0.highPanels))) = []))))))
    supTailN25To31S06G0B0_fin

private theorem supTailN25To31S06G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5645148409572965042⟩ supTailN25To31S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S06G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S06G1_head :
    checkSupportHGroupHeader ⟨579, 160⟩ supTailN25To31S06G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S06G1B0_bds :
    computeSubcellBounds ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩ ⟨false, 5645148409572965042⟩
      ⟨127633, 200000⟩ ⟨1, 1⟩ supTailN25To31S06G1B0 =
      some (⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩, ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩, ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩, ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G1B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c
      ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S06G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 34109050937125709⟩, ⟨false, 171080294138377352⟩), (⟨false, 34637017897377396⟩, ⟨false, 169221278414974850⟩), (⟨false, 35126249092895665⟩, ⟨false, 167406896007565037⟩), (⟨false, 35578740682034261⟩, ⟨false, 165635766341358606⟩), (⟨false, 35996412703810461⟩, ⟨false, 163906800423404781⟩), (⟨false, 36381055132444310⟩, ⟨false, 162218586783444145⟩), (⟨false, 36734392001575844⟩, ⟨false, 160569785111542397⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G1B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c
      ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S06G1B0.lowPanels =
      [some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 29941669861153974⟩, ⟨false, 14991331394636207⟩), (⟨false, 29358000247708173⟩, ⟨false, 14021255330526087⟩), (⟨false, 28748148503071628⟩, ⟨false, 13116486909422795⟩), (⟨false, 28117270410462155⟩, ⟨false, 12272454578593486⟩), (⟨false, 27469977867927221⟩, ⟨false, 11484918679002829⟩), (⟨false, 26810388493322971⟩, ⟨false, 10749946558292578⟩), (⟨false, 26142170309634502⟩, ⟨false, 10063889601528405⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G1B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c
      ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S06G1B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1689, 2048⟩, [⟨false, 41130436009131132⟩, ⟨false, 38228766099926409⟩, ⟨false, 35546871673575820⟩, ⟨false, 33067343179770454⟩, ⟨false, 30774191993577304⟩, ⟨false, 28652731912078557⟩, ⟨false, 26689470701003675⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G1B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c
      ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S06G1B0.highPanels =
      [some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11964749905595428⟩, ⟨false, 11786587651031212⟩, ⟨false, 11611988259387183⟩, ⟨false, 11440870148783619⟩, ⟨false, 11273153734678300⟩, ⟨false, 11108761379214047⟩, ⟨false, 10947617341879439⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S06G1B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨127633, 200000⟩ ⟨1, 1⟩ supTailN25To31S06G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 34109050937125709⟩, ⟨false, 171080294138377352⟩), (⟨false, 34637017897377396⟩, ⟨false, 169221278414974850⟩), (⟨false, 35126249092895665⟩, ⟨false, 167406896007565037⟩), (⟨false, 35578740682034261⟩, ⟨false, 165635766341358606⟩), (⟨false, 35996412703810461⟩, ⟨false, 163906800423404781⟩), (⟨false, 36381055132444310⟩, ⟨false, 162218586783444145⟩), (⟨false, 36734392001575844⟩, ⟨false, 160569785111542397⟩)]⟩,
      some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 29941669861153974⟩, ⟨false, 14991331394636207⟩), (⟨false, 29358000247708173⟩, ⟨false, 14021255330526087⟩), (⟨false, 28748148503071628⟩, ⟨false, 13116486909422795⟩), (⟨false, 28117270410462155⟩, ⟨false, 12272454578593486⟩), (⟨false, 27469977867927221⟩, ⟨false, 11484918679002829⟩), (⟨false, 26810388493322971⟩, ⟨false, 10749946558292578⟩), (⟨false, 26142170309634502⟩, ⟨false, 10063889601528405⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1689, 2048⟩, [⟨false, 41130436009131132⟩, ⟨false, 38228766099926409⟩, ⟨false, 35546871673575820⟩, ⟨false, 33067343179770454⟩, ⟨false, 30774191993577304⟩, ⟨false, 28652731912078557⟩, ⟨false, 26689470701003675⟩]⟩,
      some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11964749905595428⟩, ⟨false, 11786587651031212⟩, ⟨false, 11611988259387183⟩, ⟨false, 11440870148783619⟩, ⟨false, 11273153734678300⟩, ⟨false, 11108761379214047⟩, ⟨false, 10947617341879439⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S06G1B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5645148409572965042⟩ ⟨127633, 200000⟩ ⟨1, 1⟩ supTailN25To31S06G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S06G1B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S06G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S06G1B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S06G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S06G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 684457890502362816⟩, ⟨false, 684457890502362816⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S06G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S06G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S06G1B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S06G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S06G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN25To31S06G1B0.c ⟨⟨false, 5266182321410762360⟩, ⟨false, 5266182321410762360⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 406343885510835200⟩, ⟨false, 406343885510835200⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S06G1B0.highPanels))) = []))))))
    supTailN25To31S06G1B0_fin

private theorem supTailN25To31S06G1_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨131, 40⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5645148409572965042⟩ supTailN25To31S06G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S06G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S06G1B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S06G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip06_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip06_head supTailN25To31Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S06G0, supTailN25To31S06G1] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S06G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN25To31S06G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN25To31Strip07_dbase :
    computeStripDBaseHi supTailN25To31Strip07.rhoLo supTailN25To31Strip07.rhoHi supTailN25To31Strip07.R
      supTailN25To31Strip07.bRhoHiHi supTailN25To31Strip07.bRhoLoHi supTailN25To31Strip07.sRhoLo = some ⟨false, 6070430218711653857⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip07_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip07 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S07G0_head :
    checkSupportHGroupHeader ⟨317, 80⟩ supTailN25To31S07G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S07G0B0_bds :
    computeSubcellBounds ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ ⟨452954503, 1000000000⟩ ⟨false, 6070430218711653857⟩
      ⟨6309, 25000⟩ ⟨1, 1⟩ supTailN25To31S07G0B0 =
      some (⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩, ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩, ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩, ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S07G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c
      ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨789, 2560⟩, [(⟨false, 57367116973590113⟩, ⟨false, 197412693662906867⟩), (⟨false, 57841038278906582⟩, ⟨false, 194806714574689440⟩), (⟨false, 58248115921397770⟩, ⟨false, 192283170669609660⟩), (⟨false, 58593216977465095⟩, ⟨false, 189838574132150640⟩), (⟨false, 58880899239115041⟩, ⟨false, 187469606816401096⟩), (⟨false, 59115448115677383⟩, ⟨false, 185173111316182799⟩), (⟨false, 59300853700863899⟩, ⟨false, 182946360580129256⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S07G0B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c
      ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S07G0B0.lowPanels =
      [some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 13165779762074648⟩, ⟨false, 4598227424315788⟩), (⟨false, 12852243973504810⟩, ⟨false, 4245908807234639⟩), (⟨false, 12529422838768506⟩, ⟨false, 3920908116527567⟩), (⟨false, 12199734971430803⟩, ⟨false, 3621088826354524⟩), (⟨false, 11865322289716373⟩, ⟨false, 3344482491235821⟩), (⟨false, 11528076284630115⟩, ⟨false, 3089275474636896⟩), (⟨false, 11189661983812970⟩, ⟨false, 2853796727533344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S07G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c
      ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S07G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨1699, 2048⟩, [⟨false, 49852406891060542⟩, ⟨false, 46744550847477420⟩, ⟨false, 43841450037182104⟩, ⟨false, 41129124679272799⟩, ⟨false, 38594572892722427⟩, ⟨false, 36225701072092755⟩, ⟨false, 34011259288834331⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S07G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c
      ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S07G0B0.highPanels =
      [some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11504156012221740⟩, ⟨false, 11336952291571726⟩, ⟨false, 11172766686243420⟩, ⟨false, 11011538868578282⟩, ⟨false, 10853209783745934⟩, ⟨false, 10697721622045838⟩, ⟨false, 10545856133807182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ ⟨452954503, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨6309, 25000⟩ ⟨1, 1⟩ supTailN25To31S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨789, 2560⟩, [(⟨false, 57367116973590113⟩, ⟨false, 197412693662906867⟩), (⟨false, 57841038278906582⟩, ⟨false, 194806714574689440⟩), (⟨false, 58248115921397770⟩, ⟨false, 192283170669609660⟩), (⟨false, 58593216977465095⟩, ⟨false, 189838574132150640⟩), (⟨false, 58880899239115041⟩, ⟨false, 187469606816401096⟩), (⟨false, 59115448115677383⟩, ⟨false, 185173111316182799⟩), (⟨false, 59300853700863899⟩, ⟨false, 182946360580129256⟩)]⟩,
      some ⟨⟨789, 2560⟩, ⟨7, 20⟩, [(⟨false, 13165779762074648⟩, ⟨false, 4598227424315788⟩), (⟨false, 12852243973504810⟩, ⟨false, 4245908807234639⟩), (⟨false, 12529422838768506⟩, ⟨false, 3920908116527567⟩), (⟨false, 12199734971430803⟩, ⟨false, 3621088826354524⟩), (⟨false, 11865322289716373⟩, ⟨false, 3344482491235821⟩), (⟨false, 11528076284630115⟩, ⟨false, 3089275474636896⟩), (⟨false, 11189661983812970⟩, ⟨false, 2853796727533344⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨1699, 2048⟩, [⟨false, 49852406891060542⟩, ⟨false, 46744550847477420⟩, ⟨false, 43841450037182104⟩, ⟨false, 41129124679272799⟩, ⟨false, 38594572892722427⟩, ⟨false, 36225701072092755⟩, ⟨false, 34011259288834331⟩]⟩,
      some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11504156012221740⟩, ⟨false, 11336952291571726⟩, ⟨false, 11172766686243420⟩, ⟨false, 11011538868578282⟩, ⟨false, 10853209783745934⟩, ⟨false, 10697721622045838⟩, ⟨false, 10545856133807182⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S07G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ ⟨452954503, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6070430218711653857⟩ ⟨6309, 25000⟩ ⟨1, 1⟩ supTailN25To31S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S07G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S07G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S07G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 756417616893872363⟩, ⟨false, 756417616893872363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S07G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S07G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ supTailN25To31S07G0B0.c ⟨⟨false, 5721372966611478119⟩, ⟨false, 5721372966611478119⟩⟩ ⟨⟨false, 41961274826836242120⟩, ⟨false, 41961274826836242120⟩⟩ ⟨⟨false, 496276293625486312⟩, ⟨false, 496276293625486312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S07G0B0.highPanels))) = []))))))
    supTailN25To31S07G0B0_fin

private theorem supTailN25To31S07G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨579, 160⟩ ⟨317, 80⟩ ⟨417, 40⟩ ⟨452954503, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6070430218711653857⟩ supTailN25To31S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S07G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S07G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip07_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip07_head supTailN25To31Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S07G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN25To31Strip08_dbase :
    computeStripDBaseHi supTailN25To31Strip08.rhoLo supTailN25To31Strip08.rhoHi supTailN25To31Strip08.R
      supTailN25To31Strip08.bRhoHiHi supTailN25To31Strip08.bRhoLoHi supTailN25To31Strip08.sRhoLo = some ⟨false, 6498257583395672518⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip08_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip08 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S08G0_head :
    checkSupportHGroupHeader ⟨689, 160⟩ supTailN25To31S08G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S08G0B0_bds :
    computeSubcellBounds ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ ⟨211454121, 500000000⟩ ⟨false, 6498257583395672518⟩
      ⟨11611, 50000⟩ ⟨1, 1⟩ supTailN25To31S08G0B0 =
      some (⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩, ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩, ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩, ⟨⟨false, 823461348126406296⟩, ⟨false, 823461348126406296⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S08G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c
      ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 823461348126406296⟩, ⟨false, 823461348126406296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 77902821693131432⟩, ⟨false, 212654256547626437⟩), (⟨false, 78354385298746375⟩, ⟨false, 209648437104491747⟩), (⟨false, 78721371499990900⟩, ⟨false, 206749603402926778⟩), (⟨false, 79011036432760610⟩, ⟨false, 203952549001424390⟩), (⟨false, 79230099379494934⟩, ⟨false, 201252362474603061⟩), (⟨false, 79384781207825498⟩, ⟨false, 198644409178343846⟩), (⟨false, 79480840084732402⟩, ⟨false, 196124314204376259⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S08G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c
      ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S08G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨3731, 4608⟩, [⟨false, 56731631713970752⟩, ⟨false, 53531525427365384⟩, ⟨false, 50519797104416251⟩, ⟨false, 47684754510435306⟩, ⟨false, 45015731843336607⟩, ⟨false, 42502720323101223⟩, ⟨false, 40136327102413195⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S08G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c
      ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S08G0B0.highPanels =
      [some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14409135071618426⟩, ⟨false, 14201523661654194⟩, ⟨false, 13997686938856624⟩, ⟨false, 13797548417532000⟩, ⟨false, 13601033255311146⟩, ⟨false, 13408068216588708⟩, ⟨false, 13218581636793965⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ ⟨211454121, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11611, 50000⟩ ⟨1, 1⟩ supTailN25To31S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 77902821693131432⟩, ⟨false, 212654256547626437⟩), (⟨false, 78354385298746375⟩, ⟨false, 209648437104491747⟩), (⟨false, 78721371499990900⟩, ⟨false, 206749603402926778⟩), (⟨false, 79011036432760610⟩, ⟨false, 203952549001424390⟩), (⟨false, 79230099379494934⟩, ⟨false, 201252362474603061⟩), (⟨false, 79384781207825498⟩, ⟨false, 198644409178343846⟩), (⟨false, 79480840084732402⟩, ⟨false, 196124314204376259⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨3731, 4608⟩, [⟨false, 56731631713970752⟩, ⟨false, 53531525427365384⟩, ⟨false, 50519797104416251⟩, ⟨false, 47684754510435306⟩, ⟨false, 45015731843336607⟩, ⟨false, 42502720323101223⟩, ⟨false, 40136327102413195⟩]⟩,
      some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14409135071618426⟩, ⟨false, 14201523661654194⟩, ⟨false, 13997686938856624⟩, ⟨false, 13797548417532000⟩, ⟨false, 13601033255311146⟩, ⟨false, 13408068216588708⟩, ⟨false, 13218581636793965⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S08G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ ⟨211454121, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6498257583395672518⟩ ⟨11611, 50000⟩ ⟨1, 1⟩ supTailN25To31S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S08G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 823461348126406296⟩, ⟨false, 823461348126406296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S08G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 823461348126406296⟩, ⟨false, 823461348126406296⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S08G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S08G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ supTailN25To31S08G0B0.c ⟨⟨false, 6117689733820081767⟩, ⟨false, 6117689733820081767⟩⟩ ⟨⟨false, 49311901757340142376⟩, ⟨false, 49311901757340142376⟩⟩ ⟨⟨false, 588148099544201585⟩, ⟨false, 588148099544201585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S08G0B0.highPanels))) = []))))))
    supTailN25To31S08G0B0_fin

private theorem supTailN25To31S08G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨317, 80⟩ ⟨689, 160⟩ ⟨889, 80⟩ ⟨211454121, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6498257583395672518⟩ supTailN25To31S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S08G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S08G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip08_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip08_head supTailN25To31Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S08G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN25To31Strip09_dbase :
    computeStripDBaseHi supTailN25To31Strip09.rhoLo supTailN25To31Strip09.rhoHi supTailN25To31Strip09.R
      supTailN25To31Strip09.bRhoHiHi supTailN25To31Strip09.bRhoLoHi supTailN25To31Strip09.sRhoLo = some ⟨false, 6928186114676537094⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip09_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip09 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S09G0_head :
    checkSupportHGroupHeader ⟨93, 20⟩ supTailN25To31S09G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S09G0B0_bds :
    computeSubcellBounds ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ ⟨1981639, 5000000⟩ ⟨false, 6928186114676537094⟩
      ⟨4301, 20000⟩ ⟨1, 1⟩ supTailN25To31S09G0B0 =
      some (⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩, ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩, ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩, ⟨⟨false, 890262802767014637⟩, ⟨false, 890262802767014637⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S09G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c
      ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 890262802767014637⟩, ⟨false, 890262802767014637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 80719762076029019⟩, ⟨false, 222971909650464774⟩), (⟨false, 81567589974157357⟩, ⟨false, 220012876591429160⟩), (⟨false, 82328270848449054⟩, ⟨false, 217150333015110724⟩), (⟨false, 83008182050184940⟩, ⟨false, 214380047392326124⟩), (⟨false, 83613181689946083⟩, ⟨false, 211698002307741908⟩), (⟨false, 84148808336547602⟩, ⟨false, 209100382706633408⟩), (⟨false, 84620242440273607⟩, ⟨false, 206583564820117240⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S09G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c
      ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S09G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1699, 2048⟩, [⟨false, 70232644733251406⟩, ⟨false, 66777830958684858⟩, ⟨false, 63500972084378578⟩, ⟨false, 60392619313310069⟩, ⟨false, 57443836087551307⟩, ⟨false, 54646169895378675⟩, ⟨false, 51991625648345994⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S09G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c
      ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S09G0B0.highPanels =
      [some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12501410961314732⟩, ⟨false, 12357311515680154⟩, ⟨false, 12215251077415048⟩, ⟨false, 12075197866854595⟩, ⟨false, 11937120625747564⟩, ⟨false, 11800988608445599⟩, ⟨false, 11666771573244018⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ ⟨1981639, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4301, 20000⟩ ⟨1, 1⟩ supTailN25To31S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 80719762076029019⟩, ⟨false, 222971909650464774⟩), (⟨false, 81567589974157357⟩, ⟨false, 220012876591429160⟩), (⟨false, 82328270848449054⟩, ⟨false, 217150333015110724⟩), (⟨false, 83008182050184940⟩, ⟨false, 214380047392326124⟩), (⟨false, 83613181689946083⟩, ⟨false, 211698002307741908⟩), (⟨false, 84148808336547602⟩, ⟨false, 209100382706633408⟩), (⟨false, 84620242440273607⟩, ⟨false, 206583564820117240⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1699, 2048⟩, [⟨false, 70232644733251406⟩, ⟨false, 66777830958684858⟩, ⟨false, 63500972084378578⟩, ⟨false, 60392619313310069⟩, ⟨false, 57443836087551307⟩, ⟨false, 54646169895378675⟩, ⟨false, 51991625648345994⟩]⟩,
      some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12501410961314732⟩, ⟨false, 12357311515680154⟩, ⟨false, 12215251077415048⟩, ⟨false, 12075197866854595⟩, ⟨false, 11937120625747564⟩, ⟨false, 11800988608445599⟩, ⟨false, 11666771573244018⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S09G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ ⟨1981639, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6928186114676537094⟩ ⟨4301, 20000⟩ ⟨1, 1⟩ supTailN25To31S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S09G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 890262802767014637⟩, ⟨false, 890262802767014637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S09G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 890262802767014637⟩, ⟨false, 890262802767014637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S09G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S09G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ supTailN25To31S09G0B0.c ⟨⟨false, 6514006501028685415⟩, ⟨false, 6514006501028685415⟩⟩ ⟨⟨false, 57207027724035156579⟩, ⟨false, 57207027724035156579⟩⟩ ⟨⟨false, 687443034780456030⟩, ⟨false, 687443034780456030⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S09G0B0.highPanels))) = []))))))
    supTailN25To31S09G0B0_fin

private theorem supTailN25To31S09G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨689, 160⟩ ⟨93, 20⟩ ⟨59, 5⟩ ⟨1981639, 5000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6928186114676537094⟩ supTailN25To31S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S09G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S09G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip09_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip09_head supTailN25To31Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S09G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN25To31Strip10_dbase :
    computeStripDBaseHi supTailN25To31Strip10.rhoLo supTailN25To31Strip10.rhoHi supTailN25To31Strip10.R
      supTailN25To31Strip10.bRhoHiHi supTailN25To31Strip10.bRhoLoHi supTailN25To31Strip10.sRhoLo = some ⟨false, 7918664900778054454⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip10_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip10 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S10G0_head :
    checkSupportHGroupHeader ⟨427, 80⟩ supTailN25To31S10G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S10G0B0_bds :
    computeSubcellBounds ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩ ⟨false, 7918664900778054454⟩
      ⟨3747, 20000⟩ ⟨23747, 40000⟩ supTailN25To31S10G0B0 =
      some (⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩, ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩, ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩, ⟨⟨false, 1023392692132064341⟩, ⟨false, 1023392692132064341⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c
      ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1023392692132064341⟩, ⟨false, 1023392692132064341⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 77391755669478261⟩, ⟨false, 226794484581692632⟩), (⟨false, 78512506260924352⟩, ⟨false, 224082773760802381⟩), (⟨false, 79548706947113161⟩, ⟨false, 221447251137644202⟩), (⟨false, 80505299077956507⟩, ⟨false, 218885148595217174⟩), (⟨false, 81386964740408871⟩, ⟨false, 216394632902242074⟩), (⟨false, 82198139032157999⟩, ⟨false, 213972851612562314⟩), (⟨false, 82943451182757140⟩, ⟨false, 211616741652331767⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c
      ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S10G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1699, 2048⟩, [⟨false, 87661943882052466⟩, ⟨false, 83801327601417822⟩, ⟨false, 80118693019038065⟩, ⟨false, 76605576779533532⟩, ⟨false, 73253926929572750⟩, ⟨false, 70056082584687431⟩, ⟨false, 67004754614405380⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c
      ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S10G0B0.highPanels =
      [some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12881984895390070⟩, ⟨false, 12747825367207189⟩, ⟨false, 12615379517858530⟩, ⟨false, 12484623263784094⟩, ⟨false, 12355532877452116⟩, ⟨false, 12228084981941221⟩, ⟨false, 12102256545606467⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨3747, 20000⟩ ⟨23747, 40000⟩ supTailN25To31S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 77391755669478261⟩, ⟨false, 226794484581692632⟩), (⟨false, 78512506260924352⟩, ⟨false, 224082773760802381⟩), (⟨false, 79548706947113161⟩, ⟨false, 221447251137644202⟩), (⟨false, 80505299077956507⟩, ⟨false, 218885148595217174⟩), (⟨false, 81386964740408871⟩, ⟨false, 216394632902242074⟩), (⟨false, 82198139032157999⟩, ⟨false, 213972851612562314⟩), (⟨false, 82943451182757140⟩, ⟨false, 211616741652331767⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1699, 2048⟩, [⟨false, 87661943882052466⟩, ⟨false, 83801327601417822⟩, ⟨false, 80118693019038065⟩, ⟨false, 76605576779533532⟩, ⟨false, 73253926929572750⟩, ⟨false, 70056082584687431⟩, ⟨false, 67004754614405380⟩]⟩,
      some ⟨⟨1699, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12881984895390070⟩, ⟨false, 12747825367207189⟩, ⟨false, 12615379517858530⟩, ⟨false, 12484623263784094⟩, ⟨false, 12355532877452116⟩, ⟨false, 12228084981941221⟩, ⟨false, 12102256545606467⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S10G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7918664900778054454⟩ ⟨3747, 20000⟩ ⟨23747, 40000⟩ supTailN25To31S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S10G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1023392692132064341⟩, ⟨false, 1023392692132064341⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S10G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1023392692132064341⟩, ⟨false, 1023392692132064341⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S10G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S10G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G0B0.c ⟨⟨false, 6838179205086515614⟩, ⟨false, 6838179205086515614⟩⟩ ⟨⟨false, 71390900619279464352⟩, ⟨false, 71390900619279464352⟩⟩ ⟨⟨false, 908416226190924257⟩, ⟨false, 908416226190924257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S10G0B0.highPanels))) = []))))))
    supTailN25To31S10G0B0_fin

private theorem supTailN25To31S10G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7918664900778054454⟩ supTailN25To31S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S10G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S10G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN25To31S10G1_head :
    checkSupportHGroupHeader ⟨427, 80⟩ supTailN25To31S10G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S10G1B0_bds :
    computeSubcellBounds ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩ ⟨false, 7918664900778054454⟩
      ⟨23747, 40000⟩ ⟨1, 1⟩ supTailN25To31S10G1B0 =
      some (⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩, ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩, ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩, ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G1B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c
      ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S10G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 40183295736694629⟩, ⟨false, 220164751720406605⟩), (⟨false, 41067344252570010⟩, ⟨false, 218275588760353739⟩), (⟨false, 41911584303231696⟩, ⟨false, 216421146235723235⟩), (⟨false, 42717381975980374⟩, ⟨false, 214600615812341126⟩), (⟨false, 43486094306186730⟩, ⟨false, 212813215354414251⟩), (⟨false, 44218986914210378⟩, ⟨false, 211058248950403381⟩), (⟨false, 44917307980726895⟩, ⟨false, 209335015500030475⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G1B0_low1 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c
      ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S10G1B0.lowPanels =
      [some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 33528407221727639⟩, ⟨false, 22566419729324752⟩), (⟨false, 33563568524276256⟩, ⟨false, 21544464012179800⟩), (⟨false, 33551399783106039⟩, ⟨false, 20570149951019506⟩), (⟨false, 33495565361600099⟩, ⟨false, 19641201116372426⟩), (⟨false, 33399507182312616⟩, ⟨false, 18755452154811578⟩), (⟨false, 33266457135011538⟩, ⟨false, 17910843272236076⟩), (⟨false, 33099448816804397⟩, ⟨false, 17105414995244460⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G1B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c
      ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S10G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1715, 2048⟩, [⟨false, 85702351009934236⟩, ⟨false, 82197695184432861⟩, ⟨false, 78842246883299474⟩, ⟨false, 75629282361264910⟩, ⟨false, 72552604922504881⟩, ⟨false, 69606292136091586⟩, ⟨false, 66784683531562102⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G1B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c
      ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S10G1B0.highPanels =
      [some ⟨⟨1715, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11500322266706166⟩, ⟨false, 11371382061253968⟩, ⟨false, 11244125649244435⟩, ⟨false, 11118529149297934⟩, ⟨false, 10994569035209324⟩, ⟨false, 10872222130510893⟩, ⟨false, 10751465603120070⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S10G1B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨23747, 40000⟩ ⟨1, 1⟩ supTailN25To31S10G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 40183295736694629⟩, ⟨false, 220164751720406605⟩), (⟨false, 41067344252570010⟩, ⟨false, 218275588760353739⟩), (⟨false, 41911584303231696⟩, ⟨false, 216421146235723235⟩), (⟨false, 42717381975980374⟩, ⟨false, 214600615812341126⟩), (⟨false, 43486094306186730⟩, ⟨false, 212813215354414251⟩), (⟨false, 44218986914210378⟩, ⟨false, 211058248950403381⟩), (⟨false, 44917307980726895⟩, ⟨false, 209335015500030475⟩)]⟩,
      some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 33528407221727639⟩, ⟨false, 22566419729324752⟩), (⟨false, 33563568524276256⟩, ⟨false, 21544464012179800⟩), (⟨false, 33551399783106039⟩, ⟨false, 20570149951019506⟩), (⟨false, 33495565361600099⟩, ⟨false, 19641201116372426⟩), (⟨false, 33399507182312616⟩, ⟨false, 18755452154811578⟩), (⟨false, 33266457135011538⟩, ⟨false, 17910843272236076⟩), (⟨false, 33099448816804397⟩, ⟨false, 17105414995244460⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1715, 2048⟩, [⟨false, 85702351009934236⟩, ⟨false, 82197695184432861⟩, ⟨false, 78842246883299474⟩, ⟨false, 75629282361264910⟩, ⟨false, 72552604922504881⟩, ⟨false, 69606292136091586⟩, ⟨false, 66784683531562102⟩]⟩,
      some ⟨⟨1715, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11500322266706166⟩, ⟨false, 11371382061253968⟩, ⟨false, 11244125649244435⟩, ⟨false, 11118529149297934⟩, ⟨false, 10994569035209324⟩, ⟨false, 10872222130510893⟩, ⟨false, 10751465603120070⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S10G1B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7918664900778054454⟩ ⟨23747, 40000⟩ ⟨1, 1⟩ supTailN25To31S10G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S10G1B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S10G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S10G1B0_low0 (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S10G1B0.lowPanels)) (congrArg₂ List.append supTailN25To31S10G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1019255792535260645⟩, ⟨false, 1019255792535260645⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S10G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S10G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S10G1B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S10G1B0.highPanels)) (congrArg₂ List.append supTailN25To31S10G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ supTailN25To31S10G1B0.c ⟨⟨false, 7209239935497436722⟩, ⟨false, 7209239935497436722⟩⟩ ⟨⟨false, 74631040113672814104⟩, ⟨false, 74631040113672814104⟩⟩ ⟨⟨false, 901086818543598332⟩, ⟨false, 901086818543598332⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S10G1B0.highPanels))) = []))))))
    supTailN25To31S10G1B0_fin

private theorem supTailN25To31S10G1_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨93, 20⟩ ⟨427, 80⟩ ⟨527, 40⟩ ⟨70310479, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7918664900778054454⟩ supTailN25To31S10G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S10G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S10G1B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S10G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip10_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip10_head supTailN25To31Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S10G0, supTailN25To31S10G1] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S10G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN25To31S10G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN25To31Strip11_dbase :
    computeStripDBaseHi supTailN25To31Strip11.rhoLo supTailN25To31Strip11.rhoHi supTailN25To31Strip11.R
      supTailN25To31Strip11.bRhoHiHi supTailN25To31Strip11.bRhoLoHi supTailN25To31Strip11.sRhoLo = some ⟨false, 8786077422997303684⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31Strip11_head :
    checkSupportStripHeader [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip11 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S11G0_head :
    checkSupportHGroupHeader ⟨241, 40⟩ supTailN25To31S11G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S11G0B0_bds :
    computeSubcellBounds ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ ⟨157717867, 500000000⟩ ⟨false, 8786077422997303684⟩
      ⟨16597, 100000⟩ ⟨1, 1⟩ supTailN25To31S11G0B0 =
      some (⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩, ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩, ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩, ⟨⟨false, 1156137597835538980⟩, ⟨false, 1156137597835538980⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S11G0B0_low0 :
    evalSupportLowChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c
      ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1156137597835538980⟩, ⟨false, 1156137597835538980⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 83258789477464771⟩, ⟨false, 263043791688335255⟩), (⟨false, 84692042535953129⟩, ⟨false, 260126019932914204⟩), (⟨false, 86037071401999280⟩, ⟨false, 257283700467567050⟩), (⟨false, 87298165430682666⟩, ⟨false, 254514274410466433⟩), (⟨false, 88479348076495366⟩, ⟨false, 251815866884007932⟩), (⟨false, 89584665956303214⟩, ⟨false, 249186424012006373⟩), (⟨false, 90617979680726916⟩, ⟨false, 246622985299168783⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S11G0B0_high0 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c
      ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN25To31S11G0B0.highPanels =
      [some ⟨⟨39, 100⟩, ⟨7867, 9216⟩, [⟨false, 100456412188156060⟩, ⟨false, 97206821442106711⟩, ⟨false, 94067373267669698⟩, ⟨false, 91034235274155232⟩, ⟨false, 88103756673647614⟩, ⟨false, 85272418248569830⟩, ⟨false, 82536693330109294⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S11G0B0_high1 :
    evalSupportHighChunk16 [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c
      ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN25To31S11G0B0.highPanels =
      [some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10253909564918375⟩, ⟨false, 10176746715453989⟩, ⟨false, 10100257621645800⟩, ⟨false, 10024435910135591⟩, ⟨false, 9949275270680856⟩, ⟨false, 9874769455512156⟩, ⟨false, 9800912278697142⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN25To31S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ ⟨157717867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16597, 100000⟩ ⟨1, 1⟩ supTailN25To31S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨39, 100⟩, [(⟨false, 83258789477464771⟩, ⟨false, 263043791688335255⟩), (⟨false, 84692042535953129⟩, ⟨false, 260126019932914204⟩), (⟨false, 86037071401999280⟩, ⟨false, 257283700467567050⟩), (⟨false, 87298165430682666⟩, ⟨false, 254514274410466433⟩), (⟨false, 88479348076495366⟩, ⟨false, 251815866884007932⟩), (⟨false, 89584665956303214⟩, ⟨false, 249186424012006373⟩), (⟨false, 90617979680726916⟩, ⟨false, 246622985299168783⟩)]⟩]
      [some ⟨⟨39, 100⟩, ⟨7867, 9216⟩, [⟨false, 100456412188156060⟩, ⟨false, 97206821442106711⟩, ⟨false, 94067373267669698⟩, ⟨false, 91034235274155232⟩, ⟨false, 88103756673647614⟩, ⟨false, 85272418248569830⟩, ⟨false, 82536693330109294⟩]⟩,
      some ⟨⟨7867, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10253909564918375⟩, ⟨false, 10176746715453989⟩, ⟨false, 10100257621645800⟩, ⟨false, 10024435910135591⟩, ⟨false, 9949275270680856⟩, ⟨false, 9874769455512156⟩, ⟨false, 9800912278697142⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN25To31S11G0B0_ok :
    checkSupportSubcellSpec [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ ⟨157717867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8786077422997303684⟩ ⟨16597, 100000⟩ ⟨1, 1⟩ supTailN25To31S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN25To31S11G0B0_bds supTailN25To31Sl02_a0_eq supTailN25To31Sl02_endN_eq supTailN25To31Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1156137597835538980⟩, ⟨false, 1156137597835538980⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S11G0B0.lowPanels)) (congrArg₂ List.append supTailN25To31S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1156137597835538980⟩, ⟨false, 1156137597835538980⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN25To31S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN25To31S11G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN25To31S11G0B0.highPanels)) (congrArg₂ List.append supTailN25To31S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ supTailN25To31S11G0B0.c ⟨⟨false, 8099273569863100007⟩, ⟨false, 8099273569863100007⟩⟩ ⟨⟨false, 94233718391080469713⟩, ⟨false, 94233718391080469713⟩⟩ ⟨⟨false, 1159362662408432917⟩, ⟨false, 1159362662408432917⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN25To31S11G0B0.highPanels))) = []))))))
    supTailN25To31S11G0B0_fin

private theorem supTailN25To31S11G0_ok :
    checkSupportHGroupSpec [25, 26, 27, 28, 29, 30, 31] ⟨427, 80⟩ ⟨241, 40⟩ ⟨291, 20⟩ ⟨157717867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 8786077422997303684⟩ supTailN25To31S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN25To31S11G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN25To31S11G0B0] at hsc
  cases hsc with
  | head => exact supTailN25To31S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN25To31Strip11_ok :
    checkSupportStripSpec [25, 26, 27, 28, 29, 30, 31] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN25To31Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN25To31Strip11_head supTailN25To31Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN25To31S11G0] at hgrp
  cases hgrp with
  | head => exact supTailN25To31S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
