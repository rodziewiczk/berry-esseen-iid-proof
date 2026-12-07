module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ASl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip03_dbase :
    computeStripDBaseHi supTailN10To14AStrip03.rhoLo supTailN10To14AStrip03.rhoHi supTailN10To14AStrip03.R
      supTailN10To14AStrip03.bRhoHiHi supTailN10To14AStrip03.bRhoLoHi supTailN10To14AStrip03.sRhoLo = some ⟨false, 3982248399622108897⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip03_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G0_head :
    checkSupportHGroupHeader ⟨1479, 640⟩ supTailN10To14AS03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G0B0_bds :
    computeSubcellBounds ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩ ⟨false, 3982248399622108897⟩
      ⟨5409, 12500⟩ ⟨17909, 25000⟩ supTailN10To14AS03G0B0 =
      some (⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩, ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩, ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩, ⟨⟨false, 424938187123578923⟩, ⟨false, 424938187123578923⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c
      ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 424938187123578923⟩, ⟨false, 424938187123578923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 69114865336133313⟩, ⟨false, 192994475905216478⟩), (⟨false, 69656804403366080⟩, ⟨false, 185993389375542463⟩), (⟨false, 69872936258449432⟩, ⟨false, 179633168549311312⟩), (⟨false, 69871096568178171⟩, ⟨false, 173833135956107248⟩), (⟨false, 69715518067330375⟩, ⟨false, 168524670453942741⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c
      ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨3701, 4608⟩, [⟨false, 35242503040447861⟩, ⟨false, 29156486257452117⟩, ⟨false, 24198608384269311⟩, ⟨false, 20150056547688458⟩, ⟨false, 16835758519427082⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c
      ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G0B0.highPanels =
      [some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14736389677277298⟩, ⟨false, 14167460467628277⟩, ⟨false, 13628758947080329⟩, ⟨false, 13118206219680501⟩, ⟨false, 12636078893427247⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5409, 12500⟩ ⟨17909, 25000⟩ supTailN10To14AS03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 69114865336133313⟩, ⟨false, 192994475905216478⟩), (⟨false, 69656804403366080⟩, ⟨false, 185993389375542463⟩), (⟨false, 69872936258449432⟩, ⟨false, 179633168549311312⟩), (⟨false, 69871096568178171⟩, ⟨false, 173833135956107248⟩), (⟨false, 69715518067330375⟩, ⟨false, 168524670453942741⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨3701, 4608⟩, [⟨false, 35242503040447861⟩, ⟨false, 29156486257452117⟩, ⟨false, 24198608384269311⟩, ⟨false, 20150056547688458⟩, ⟨false, 16835758519427082⟩]⟩,
      some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14736389677277298⟩, ⟨false, 14167460467628277⟩, ⟨false, 13628758947080329⟩, ⟨false, 13118206219680501⟩, ⟨false, 12636078893427247⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ ⟨5409, 12500⟩ ⟨17909, 25000⟩ supTailN10To14AS03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS03G0B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 424938187123578923⟩, ⟨false, 424938187123578923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 424938187123578923⟩, ⟨false, 424938187123578923⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS03G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G0B0.c ⟨⟨false, 3490236388592546334⟩, ⟨false, 3490236388592546334⟩⟩ ⟨⟨false, 13053857346069861123⟩, ⟨false, 13053857346069861123⟩⟩ ⟨⟨false, 156621645232864356⟩, ⟨false, 156621645232864356⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G0B0.highPanels))) = []))))))
    supTailN10To14AS03G0B0_fin

private theorem supTailN10To14AS03G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ supTailN10To14AS03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS03G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS03G1_head :
    checkSupportHGroupHeader ⟨1479, 640⟩ supTailN10To14AS03G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G1B0_bds :
    computeSubcellBounds ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩ ⟨false, 3982248399622108897⟩
      ⟨17909, 25000⟩ ⟨42909, 50000⟩ supTailN10To14AS03G1B0 =
      some (⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩, ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩, ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩, ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c
      ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 51945029243677045⟩, ⟨false, 197684855432979752⟩), (⟨false, 52614454172979542⟩, ⟨false, 191120302279524029⟩), (⟨false, 52970548944540860⟩, ⟨false, 185078951236676552⟩), (⟨false, 53079136297052003⟩, ⟨false, 179504826223174842⟩), (⟨false, 52994612582970018⟩, ⟨false, 174349060953711489⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G1B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c
      ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G1B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 11054716607472268⟩, ⟨false, 4061722509993829⟩), (⟨false, 10218715040429756⟩, ⟨false, 3282237779369597⟩), (⟨false, 9378403489058023⟩, ⟨false, 2654020988046370⟩), (⟨false, 8557543487510890⟩, ⟨false, 2147470908313633⟩), (⟨false, 7772012069219109⟩, ⟨false, 1738813213466194⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c
      ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G1B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨929, 1152⟩, [⟨false, 38028537984597855⟩, ⟨false, 31818333415970366⟩, ⟨false, 26683930670292256⟩, ⟨false, 22431611019947329⟩, ⟨false, 18903455951554383⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c
      ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G1B0.highPanels =
      [some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14476911804770993⟩, ⟨false, 13931144538945013⟩, ⟨false, 13413921808854871⟩, ⟨false, 12922764620902084⟩, ⟨false, 12455735101228478⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17909, 25000⟩ ⟨42909, 50000⟩ supTailN10To14AS03G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 51945029243677045⟩, ⟨false, 197684855432979752⟩), (⟨false, 52614454172979542⟩, ⟨false, 191120302279524029⟩), (⟨false, 52970548944540860⟩, ⟨false, 185078951236676552⟩), (⟨false, 53079136297052003⟩, ⟨false, 179504826223174842⟩), (⟨false, 52994612582970018⟩, ⟨false, 174349060953711489⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 11054716607472268⟩, ⟨false, 4061722509993829⟩), (⟨false, 10218715040429756⟩, ⟨false, 3282237779369597⟩), (⟨false, 9378403489058023⟩, ⟨false, 2654020988046370⟩), (⟨false, 8557543487510890⟩, ⟨false, 2147470908313633⟩), (⟨false, 7772012069219109⟩, ⟨false, 1738813213466194⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨929, 1152⟩, [⟨false, 38028537984597855⟩, ⟨false, 31818333415970366⟩, ⟨false, 26683930670292256⟩, ⟨false, 22431611019947329⟩, ⟨false, 18903455951554383⟩]⟩,
      some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14476911804770993⟩, ⟨false, 13931144538945013⟩, ⟨false, 13413921808854871⟩, ⟨false, 12922764620902084⟩, ⟨false, 12455735101228478⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ ⟨17909, 25000⟩ ⟨42909, 50000⟩ supTailN10To14AS03G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS03G1B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G1B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 422181167405915492⟩, ⟨false, 422181167405915492⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G1B0.c ⟨⟨false, 3643295886118083085⟩, ⟨false, 3643295886118083085⟩⟩ ⟨⟨false, 14088394757512998485⟩, ⟨false, 14088394757512998485⟩⟩ ⟨⟨false, 154595900414748085⟩, ⟨false, 154595900414748085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G1B0.highPanels))) = []))))))
    supTailN10To14AS03G1B0_fin

private theorem supTailN10To14AS03G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ supTailN10To14AS03G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS03G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS03G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS03G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS03G2_head :
    checkSupportHGroupHeader ⟨1479, 640⟩ supTailN10To14AS03G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G2B0_bds :
    computeSubcellBounds ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩ ⟨false, 3982248399622108897⟩
      ⟨42909, 50000⟩ ⟨92909, 100000⟩ supTailN10To14AS03G2B0 =
      some (⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩, ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩, ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩, ⟨⟨false, 412300843574206890⟩, ⟨false, 412300843574206890⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c
      ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 412300843574206890⟩, ⟨false, 412300843574206890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 63146719254763484⟩, ⟨false, 201818919493407468⟩), (⟨false, 63097002336049229⟩, ⟨false, 194483032401851960⟩), (⟨false, 62717702161154055⟩, ⟨false, 187820897520765085⟩), (⟨false, 62094697913167417⟩, ⟨false, 181746865880645501⟩), (⟨false, 61295577708154389⟩, ⟨false, 176188254162393975⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c
      ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨929, 1152⟩, [⟨false, 37760350464088424⟩, ⟨false, 31570021346243481⟩, ⟨false, 26455380091449166⟩, ⟨false, 22222204295834345⟩, ⟨false, 18712254966065100⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c
      ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G2B0.highPanels =
      [some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14394543352679960⟩, ⟨false, 13844570566660626⟩, ⟨false, 13323706379063962⟩, ⟨false, 12829290166577302⟩, ⟨false, 12359413241523943⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨42909, 50000⟩ ⟨92909, 100000⟩ supTailN10To14AS03G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 63146719254763484⟩, ⟨false, 201818919493407468⟩), (⟨false, 63097002336049229⟩, ⟨false, 194483032401851960⟩), (⟨false, 62717702161154055⟩, ⟨false, 187820897520765085⟩), (⟨false, 62094697913167417⟩, ⟨false, 181746865880645501⟩), (⟨false, 61295577708154389⟩, ⟨false, 176188254162393975⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨929, 1152⟩, [⟨false, 37760350464088424⟩, ⟨false, 31570021346243481⟩, ⟨false, 26455380091449166⟩, ⟨false, 22222204295834345⟩, ⟨false, 18712254966065100⟩]⟩,
      some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14394543352679960⟩, ⟨false, 13844570566660626⟩, ⟨false, 13323706379063962⟩, ⟨false, 12829290166577302⟩, ⟨false, 12359413241523943⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ ⟨42909, 50000⟩ ⟨92909, 100000⟩ supTailN10To14AS03G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS03G2B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 412300843574206890⟩, ⟨false, 412300843574206890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 412300843574206890⟩, ⟨false, 412300843574206890⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS03G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G2B0.c ⟨⟨false, 3639181097584124104⟩, ⟨false, 3639181097584124104⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 147444544084526281⟩, ⟨false, 147444544084526281⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G2B0.highPanels))) = []))))))
    supTailN10To14AS03G2B0_fin

private theorem supTailN10To14AS03G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ supTailN10To14AS03G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS03G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS03G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS03G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS03G3_head :
    checkSupportHGroupHeader ⟨1479, 640⟩ supTailN10To14AS03G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G3B0_bds :
    computeSubcellBounds ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩ ⟨false, 3982248399622108897⟩
      ⟨92909, 100000⟩ ⟨1, 1⟩ supTailN10To14AS03G3B0 =
      some (⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩, ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩, ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩, ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G3B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c
      ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 49304799877470204⟩, ⟨false, 199448584722486767⟩), (⟨false, 50012172010441736⟩, ⟨false, 192905096798645593⟩), (⟨false, 50417557179562055⟩, ⟨false, 186874251303013431⟩), (⟨false, 50581055268998872⟩, ⟨false, 181302730015634184⟩), (⟨false, 50553705321629530⟩, ⟨false, 176143164356588238⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G3B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c
      ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G3B0.lowPanels =
      [some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 10064716020345360⟩, ⟨false, 4262073689361672⟩), (⟨false, 9257900337624764⟩, ⟨false, 3456147303800127⟩), (⟨false, 8452790638008395⟩, ⟨false, 2803384383171845⟩), (⟨false, 7673106270608160⟩, ⟨false, 2274537509067275⟩), (⟨false, 6935095133533022⟩, ⟨false, 1845969517473977⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G3B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c
      ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS03G3B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨7795, 9216⟩, [⟨false, 43478337109529190⟩, ⟨false, 36894254754442911⟩, ⟨false, 31408134534049366⟩, ⟨false, 26827301829140963⟩, ⟨false, 22992906456078473⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G3B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c
      ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS03G3B0.highPanels =
      [some ⟨⟨7795, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10278173706841246⟩, ⟨false, 9991944719087460⟩, ⟨false, 9715764799964420⟩, ⟨false, 9449242796175537⟩, ⟨false, 9192003608834108⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS03G3B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨92909, 100000⟩ ⟨1, 1⟩ supTailN10To14AS03G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4057, 12800⟩, [(⟨false, 49304799877470204⟩, ⟨false, 199448584722486767⟩), (⟨false, 50012172010441736⟩, ⟨false, 192905096798645593⟩), (⟨false, 50417557179562055⟩, ⟨false, 186874251303013431⟩), (⟨false, 50581055268998872⟩, ⟨false, 181302730015634184⟩), (⟨false, 50553705321629530⟩, ⟨false, 176143164356588238⟩)]⟩,
      some ⟨⟨4057, 12800⟩, ⟨9, 25⟩, [(⟨false, 10064716020345360⟩, ⟨false, 4262073689361672⟩), (⟨false, 9257900337624764⟩, ⟨false, 3456147303800127⟩), (⟨false, 8452790638008395⟩, ⟨false, 2803384383171845⟩), (⟨false, 7673106270608160⟩, ⟨false, 2274537509067275⟩), (⟨false, 6935095133533022⟩, ⟨false, 1845969517473977⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨7795, 9216⟩, [⟨false, 43478337109529190⟩, ⟨false, 36894254754442911⟩, ⟨false, 31408134534049366⟩, ⟨false, 26827301829140963⟩, ⟨false, 22992906456078473⟩]⟩,
      some ⟨⟨7795, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10278173706841246⟩, ⟨false, 9991944719087460⟩, ⟨false, 9715764799964420⟩, ⟨false, 9449242796175537⟩, ⟨false, 9192003608834108⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS03G3B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ ⟨92909, 100000⟩ ⟨1, 1⟩ supTailN10To14AS03G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS03G3B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G3B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS03G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 406586445378163596⟩, ⟨false, 406586445378163596⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS03G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G3B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS03G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS03G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ supTailN10To14AS03G3B0.c ⟨⟨false, 3675558557985974630⟩, ⟨false, 3675558557985974630⟩⟩ ⟨⟨false, 14233667335195917977⟩, ⟨false, 14233667335195917977⟩⟩ ⟨⟨false, 143385769893868844⟩, ⟨false, 143385769893868844⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS03G3B0.highPanels))) = []))))))
    supTailN10To14AS03G3B0_fin

private theorem supTailN10To14AS03G3_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨693, 320⟩ ⟨1479, 640⟩ ⟨2279, 320⟩ ⟨83844883, 125000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3982248399622108897⟩ supTailN10To14AS03G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS03G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS03G3B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS03G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip03_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip03_head supTailN10To14AStrip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS03G0, supTailN10To14AS03G1, supTailN10To14AS03G2, supTailN10To14AS03G3] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS03G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS03G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS03G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN10To14AS03G3_ok
        | tail _ hgrp =>
          nomatch hgrp

private theorem supTailN10To14AStrip04_dbase :
    computeStripDBaseHi supTailN10To14AStrip04.rhoLo supTailN10To14AStrip04.rhoHi supTailN10To14AStrip04.R
      supTailN10To14AStrip04.bRhoHiHi supTailN10To14AStrip04.bRhoLoHi supTailN10To14AStrip04.sRhoLo = some ⟨false, 4154940792580924468⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip04_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G0_head :
    checkSupportHGroupHeader ⟨393, 160⟩ supTailN10To14AS04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G0B0_bds :
    computeSubcellBounds ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩ ⟨false, 4154940792580924468⟩
      ⟨5089, 12500⟩ ⟨17589, 25000⟩ supTailN10To14AS04G0B0 =
      some (⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩, ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩, ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩, ⟨⟨false, 455417960290464476⟩, ⟨false, 455417960290464476⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c
      ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 455417960290464476⟩, ⟨false, 455417960290464476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 73222745006010174⟩, ⟨false, 201222945696006542⟩), (⟨false, 73998888081534713⟩, ⟨false, 194056579509749112⟩), (⟨false, 74407062183895323⟩, ⟨false, 187530324283700393⟩), (⟨false, 74541667252304903⟩, ⟨false, 181566145175990045⟩), (⟨false, 74503806756833746⟩, ⟨false, 176096943152526209⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c
      ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨929, 1152⟩, [⟨false, 40315450308462578⟩, ⟨false, 33794958287405203⟩, ⟨false, 28395028560495868⟩, ⟨false, 23915332151844780⟩, ⟨false, 20192321348138372⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c
      ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS04G0B0.highPanels =
      [some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14471257398713708⟩, ⟨false, 13925199970944393⟩, ⟨false, 13407725702502844⟩, ⟨false, 12916343150375535⟩, ⟨false, 12449116466901258⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5089, 12500⟩ ⟨17589, 25000⟩ supTailN10To14AS04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 73222745006010174⟩, ⟨false, 201222945696006542⟩), (⟨false, 73998888081534713⟩, ⟨false, 194056579509749112⟩), (⟨false, 74407062183895323⟩, ⟨false, 187530324283700393⟩), (⟨false, 74541667252304903⟩, ⟨false, 181566145175990045⟩), (⟨false, 74503806756833746⟩, ⟨false, 176096943152526209⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨929, 1152⟩, [⟨false, 40315450308462578⟩, ⟨false, 33794958287405203⟩, ⟨false, 28395028560495868⟩, ⟨false, 23915332151844780⟩, ⟨false, 20192321348138372⟩]⟩,
      some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14471257398713708⟩, ⟨false, 13925199970944393⟩, ⟨false, 13407725702502844⟩, ⟨false, 12916343150375535⟩, ⟨false, 12449116466901258⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ ⟨5089, 12500⟩ ⟨17589, 25000⟩ supTailN10To14AS04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS04G0B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 455417960290464476⟩, ⟨false, 455417960290464476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 455417960290464476⟩, ⟨false, 455417960290464476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS04G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G0B0.c ⟨⟨false, 3643012899471761144⟩, ⟨false, 3643012899471761144⟩⟩ ⟨⟨false, 14889909982271820212⟩, ⟨false, 14889909982271820212⟩⟩ ⟨⟨false, 179895611042361103⟩, ⟨false, 179895611042361103⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS04G0B0.highPanels))) = []))))))
    supTailN10To14AS04G0B0_fin

private theorem supTailN10To14AS04G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ supTailN10To14AS04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS04G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS04G1_head :
    checkSupportHGroupHeader ⟨393, 160⟩ supTailN10To14AS04G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G1B0_bds :
    computeSubcellBounds ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩ ⟨false, 4154940792580924468⟩
      ⟨17589, 25000⟩ ⟨42589, 50000⟩ supTailN10To14AS04G1B0 =
      some (⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩, ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩, ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩, ⟨⟨false, 452201010449904524⟩, ⟨false, 452201010449904524⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c
      ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 452201010449904524⟩, ⟨false, 452201010449904524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 69890198991243258⟩, ⟨false, 210847142954481310⟩), (⟨false, 70296412298351724⟩, ⟨false, 203357330153877366⟩), (⟨false, 70326469083256077⟩, ⟨false, 196536306741480477⟩), (⟨false, 70076824537329785⟩, ⟨false, 190302378495230247⟩), (⟨false, 69648000640965646⟩, ⟨false, 184585309654729773⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c
      ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨3731, 4608⟩, [⟨false, 42568917934571928⟩, ⟨false, 36049487313263380⟩, ⟨false, 30579349941297775⟩, ⟨false, 25983954151286609⟩, ⟨false, 22118450693320518⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c
      ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS04G1B0.highPanels =
      [some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 13924347351911679⟩, ⟨false, 13389137899516902⟩, ⟨false, 12879950212235778⟩, ⟨false, 12396319353152544⟩, ⟨false, 11936720474948706⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17589, 25000⟩ ⟨42589, 50000⟩ supTailN10To14AS04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 69890198991243258⟩, ⟨false, 210847142954481310⟩), (⟨false, 70296412298351724⟩, ⟨false, 203357330153877366⟩), (⟨false, 70326469083256077⟩, ⟨false, 196536306741480477⟩), (⟨false, 70076824537329785⟩, ⟨false, 190302378495230247⟩), (⟨false, 69648000640965646⟩, ⟨false, 184585309654729773⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨3731, 4608⟩, [⟨false, 42568917934571928⟩, ⟨false, 36049487313263380⟩, ⟨false, 30579349941297775⟩, ⟨false, 25983954151286609⟩, ⟨false, 22118450693320518⟩]⟩,
      some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 13924347351911679⟩, ⟨false, 13389137899516902⟩, ⟨false, 12879950212235778⟩, ⟨false, 12396319353152544⟩, ⟨false, 11936720474948706⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ ⟨17589, 25000⟩ ⟨42589, 50000⟩ supTailN10To14AS04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS04G1B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 452201010449904524⟩, ⟨false, 452201010449904524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS04G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 452201010449904524⟩, ⟨false, 452201010449904524⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS04G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS04G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G1B0.c ⟨⟨false, 3795097576980901168⟩, ⟨false, 3795097576980901168⟩⟩ ⟨⟨false, 15995572075562000889⟩, ⟨false, 15995572075562000889⟩⟩ ⟨⟨false, 177363118854865585⟩, ⟨false, 177363118854865585⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS04G1B0.highPanels))) = []))))))
    supTailN10To14AS04G1B0_fin

private theorem supTailN10To14AS04G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ supTailN10To14AS04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS04G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS04G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS04G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS04G2_head :
    checkSupportHGroupHeader ⟨393, 160⟩ supTailN10To14AS04G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G2B0_bds :
    computeSubcellBounds ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩ ⟨false, 4154940792580924468⟩
      ⟨42589, 50000⟩ ⟨1, 1⟩ supTailN10To14AS04G2B0 =
      some (⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩, ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩, ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩, ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c
      ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1849, 6400⟩, [(⟨false, 41555846824964543⟩, ⟨false, 201447799605330261⟩), (⟨false, 42822791363003299⟩, ⟨false, 195743477807904049⟩), (⟨false, 43813939875105071⟩, ⟨false, 190404664622481584⟩), (⟨false, 44568320325899964⟩, ⟨false, 185400723904508100⟩), (⟨false, 45120638233515144⟩, ⟨false, 180703945368610710⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G2B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c
      ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS04G2B0.lowPanels =
      [some ⟨⟨1849, 6400⟩, ⟨19, 50⟩, [(⟨false, 24471249730307938⟩, ⟨false, 12102339588965841⟩), (⟨false, 23108052285585096⟩, ⟨false, 10137283245644457⟩), (⟨false, 21663183174826357⟩, ⟨false, 8498736163692981⟩), (⟨false, 20191022423318912⟩, ⟨false, 7131217262728112⟩), (⟨false, 18732648744710291⟩, ⟨false, 5988872666877875⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c
      ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS04G2B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨3721, 4608⟩, [⟨false, 44028312021303355⟩, ⟨false, 37557158643461301⟩, ⟨false, 32087615224462236⟩, ⟨false, 27459258169676342⟩, ⟨false, 23538015420983091⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c
      ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS04G2B0.highPanels =
      [some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14830861916914880⟩, ⟨false, 14314301930384414⟩, ⟨false, 13820887562882554⟩, ⟨false, 13349729659585078⟩, ⟨false, 12900918101116172⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨42589, 50000⟩ ⟨1, 1⟩ supTailN10To14AS04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1849, 6400⟩, [(⟨false, 41555846824964543⟩, ⟨false, 201447799605330261⟩), (⟨false, 42822791363003299⟩, ⟨false, 195743477807904049⟩), (⟨false, 43813939875105071⟩, ⟨false, 190404664622481584⟩), (⟨false, 44568320325899964⟩, ⟨false, 185400723904508100⟩), (⟨false, 45120638233515144⟩, ⟨false, 180703945368610710⟩)]⟩,
      some ⟨⟨1849, 6400⟩, ⟨19, 50⟩, [(⟨false, 24471249730307938⟩, ⟨false, 12102339588965841⟩), (⟨false, 23108052285585096⟩, ⟨false, 10137283245644457⟩), (⟨false, 21663183174826357⟩, ⟨false, 8498736163692981⟩), (⟨false, 20191022423318912⟩, ⟨false, 7131217262728112⟩), (⟨false, 18732648744710291⟩, ⟨false, 5988872666877875⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨3721, 4608⟩, [⟨false, 44028312021303355⟩, ⟨false, 37557158643461301⟩, ⟨false, 32087615224462236⟩, ⟨false, 27459258169676342⟩, ⟨false, 23538015420983091⟩]⟩,
      some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14830861916914880⟩, ⟨false, 14314301930384414⟩, ⟨false, 13820887562882554⟩, ⟨false, 13349729659585078⟩, ⟨false, 12900918101116172⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS04G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ ⟨42589, 50000⟩ ⟨1, 1⟩ supTailN10To14AS04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS04G2B0_bds supTailN10To14ASl02_a0_eq supTailN10To14ASl02_endN_eq supTailN10To14ASl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS04G2B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS04G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS04G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 442689284457401693⟩, ⟨false, 442689284457401693⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS04G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS04G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS04G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ supTailN10To14AS04G2B0.c ⟨⟨false, 3876851353473924897⟩, ⟨false, 3876851353473924897⟩⟩ ⟨⟨false, 16169538693254331806⟩, ⟨false, 16169538693254331806⟩⟩ ⟨⟨false, 169980178000265970⟩, ⟨false, 169980178000265970⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS04G2B0.highPanels))) = []))))))
    supTailN10To14AS04G2B0_fin

private theorem supTailN10To14AS04G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨1479, 640⟩ ⟨393, 160⟩ ⟨593, 80⟩ ⟨644918249, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4154940792580924468⟩ supTailN10To14AS04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS04G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS04G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS04G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip04_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip04_head supTailN10To14AStrip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS04G0, supTailN10To14AS04G1, supTailN10To14AS04G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS04G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
