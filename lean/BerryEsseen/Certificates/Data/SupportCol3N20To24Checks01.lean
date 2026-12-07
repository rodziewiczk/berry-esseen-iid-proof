module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N20To24Data

/-!
# Bounded-Support Prawitz Cover `20 ≤ n ≤ 24` on `[9/8, 6/5]` (`R = 3`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N20To24Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip08_dbase :
    computeStripDBaseHi supCol3N20To24Strip08.rhoLo supCol3N20To24Strip08.rhoHi supCol3N20To24Strip08.R
      supCol3N20To24Strip08.bRhoHiHi supCol3N20To24Strip08.bRhoLoHi supCol3N20To24Strip08.sRhoLo = some ⟨false, 2432956588440397249⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip08_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip08 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S08G0_head :
    checkSupportHGroupHeader ⟨93, 80⟩ supCol3N20To24S08G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S08G0B0_bds :
    computeSubcellBounds ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ ⟨473876727, 500000000⟩ ⟨false, 2432956588440397249⟩
      ⟨86021, 100000⟩ ⟨1, 1⟩ supCol3N20To24S08G0B0 =
      some (⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩, ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩, ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩, ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S08G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c
      ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11425330878267504⟩, ⟨false, 100066536926856511⟩), (⟨false, 11315422752784638⟩, ⟨false, 97966729906732285⟩), (⟨false, 11197844589200434⟩, ⟨false, 95980525818650308⟩), (⟨false, 11074744275533514⟩, ⟨false, 94099534133568604⟩), (⟨false, 10947904028482654⟩, ⟨false, 92316230915631681⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S08G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c
      ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S08G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1580035317638573⟩, ⟨false, 1256083831088673⟩), (⟨false, 1365816105042692⟩, ⟨false, 1043169992908198⟩), (⟨false, 1179750023440665⟩, ⟨false, 867341856890594⟩), (⟨false, 1018404824792892⟩, ⟨false, 721946679023254⟩), (⟨false, 878685430966758⟩, ⟨false, 601562914150106⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S08G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c
      ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S08G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨373, 512⟩, [⟨false, 201743199234795⟩, ⟨false, 155567536011272⟩, ⟨false, 120441284207267⟩, ⟨false, 93569678641333⟩, ⟨false, 72842288848677⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S08G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c
      ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S08G0B0.highPanels =
      [some ⟨⟨373, 512⟩, ⟨1023, 1024⟩, [⟨false, 6496862926167298⟩, ⟨false, 6201174199062290⟩, ⟨false, 5932074927855910⟩, ⟨false, 5686752020240504⟩, ⟨false, 5461650168247750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ ⟨473876727, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨86021, 100000⟩ ⟨1, 1⟩ supCol3N20To24S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11425330878267504⟩, ⟨false, 100066536926856511⟩), (⟨false, 11315422752784638⟩, ⟨false, 97966729906732285⟩), (⟨false, 11197844589200434⟩, ⟨false, 95980525818650308⟩), (⟨false, 11074744275533514⟩, ⟨false, 94099534133568604⟩), (⟨false, 10947904028482654⟩, ⟨false, 92316230915631681⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1580035317638573⟩, ⟨false, 1256083831088673⟩), (⟨false, 1365816105042692⟩, ⟨false, 1043169992908198⟩), (⟨false, 1179750023440665⟩, ⟨false, 867341856890594⟩), (⟨false, 1018404824792892⟩, ⟨false, 721946679023254⟩), (⟨false, 878685430966758⟩, ⟨false, 601562914150106⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨373, 512⟩, [⟨false, 201743199234795⟩, ⟨false, 155567536011272⟩, ⟨false, 120441284207267⟩, ⟨false, 93569678641333⟩, ⟨false, 72842288848677⟩]⟩,
      some ⟨⟨373, 512⟩, ⟨1023, 1024⟩, [⟨false, 6496862926167298⟩, ⟨false, 6201174199062290⟩, ⟨false, 5932074927855910⟩, ⟨false, 5686752020240504⟩, ⟨false, 5461650168247750⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S08G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ ⟨473876727, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2432956588440397249⟩ ⟨86021, 100000⟩ ⟨1, 1⟩ supCol3N20To24S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S08G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S08G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S08G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S08G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 129353711120233125⟩, ⟨false, 129353711120233125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S08G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S08G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S08G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ supCol3N20To24S08G0B0.c ⟨⟨false, 2432956588440397249⟩, ⟨false, 2432956588440397249⟩⟩ ⟨⟨false, 2009377479457647591⟩, ⟨false, 2009377479457647591⟩⟩ ⟨⟨false, 14513028435775915⟩, ⟨false, 14513028435775915⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S08G0B0.highPanels))) = []))))))
    supCol3N20To24S08G0B0_fin

private theorem supCol3N20To24S08G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨741, 640⟩ ⟨93, 80⟩ ⟨3, 1⟩ ⟨473876727, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2432956588440397249⟩ supCol3N20To24S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S08G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S08G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip08_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip08_head supCol3N20To24Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S08G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip09_dbase :
    computeStripDBaseHi supCol3N20To24Strip09.rhoLo supCol3N20To24Strip09.rhoHi supCol3N20To24Strip09.R
      supCol3N20To24Strip09.bRhoHiHi supCol3N20To24Strip09.bRhoLoHi supCol3N20To24Strip09.sRhoLo = some ⟨false, 2436687743341817708⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip09_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip09 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S09G0_head :
    checkSupportHGroupHeader ⟨747, 640⟩ supCol3N20To24S09G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S09G0B0_bds :
    computeSubcellBounds ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ ⟨189260443, 200000000⟩ ⟨false, 2436687743341817708⟩
      ⟨21419, 25000⟩ ⟨1, 1⟩ supCol3N20To24S09G0B0 =
      some (⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩, ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩, ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩, ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S09G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c
      ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11512052055358994⟩, ⟨false, 100796548428006351⟩), (⟨false, 11407275585808879⟩, ⟨false, 98691444637260904⟩), (⟨false, 11294186383821443⟩, ⟨false, 96699323052334374⟩), (⟨false, 11174977306823319⟩, ⟨false, 94811627629487395⟩), (⟨false, 11051475015481567⟩, ⟨false, 93021458793109323⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S09G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c
      ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S09G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1755215389847761⟩, ⟨false, 1362397649687472⟩), (⟨false, 1531444360674207⟩, ⟨false, 1137641576276316⟩), (⟨false, 1335745348713782⟩, ⟨false, 951234299927051⟩), (⟨false, 1164816944098714⟩, ⟨false, 796399855510832⟩), (⟨false, 1015667038301799⟩, ⟨false, 667602133957450⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S09G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c
      ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S09G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3003, 4096⟩, [⟨false, 243247504191463⟩, ⟨false, 188088626815566⟩, ⟨false, 146015483734960⟩, ⟨false, 113754050409269⟩, ⟨false, 88831754188162⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S09G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c
      ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S09G0B0.highPanels =
      [some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 5866669970641594⟩, ⟨false, 5583903418512406⟩, ⟨false, 5326380494449545⟩, ⟨false, 5092556810778841⟩, ⟨false, 4878642168266938⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ ⟨189260443, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨21419, 25000⟩ ⟨1, 1⟩ supCol3N20To24S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11512052055358994⟩, ⟨false, 100796548428006351⟩), (⟨false, 11407275585808879⟩, ⟨false, 98691444637260904⟩), (⟨false, 11294186383821443⟩, ⟨false, 96699323052334374⟩), (⟨false, 11174977306823319⟩, ⟨false, 94811627629487395⟩), (⟨false, 11051475015481567⟩, ⟨false, 93021458793109323⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1755215389847761⟩, ⟨false, 1362397649687472⟩), (⟨false, 1531444360674207⟩, ⟨false, 1137641576276316⟩), (⟨false, 1335745348713782⟩, ⟨false, 951234299927051⟩), (⟨false, 1164816944098714⟩, ⟨false, 796399855510832⟩), (⟨false, 1015667038301799⟩, ⟨false, 667602133957450⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3003, 4096⟩, [⟨false, 243247504191463⟩, ⟨false, 188088626815566⟩, ⟨false, 146015483734960⟩, ⟨false, 113754050409269⟩, ⟨false, 88831754188162⟩]⟩,
      some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 5866669970641594⟩, ⟨false, 5583903418512406⟩, ⟨false, 5326380494449545⟩, ⟨false, 5092556810778841⟩, ⟨false, 4878642168266938⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S09G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ ⟨189260443, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2436687743341817708⟩ ⟨21419, 25000⟩ ⟨1, 1⟩ supCol3N20To24S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S09G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S09G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S09G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S09G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 131290091579666926⟩, ⟨false, 131290091579666926⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S09G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S09G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S09G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ supCol3N20To24S09G0B0.c ⟨⟨false, 2436687743341817708⟩, ⟨false, 2436687743341817708⟩⟩ ⟨⟨false, 2034082940270651454⟩, ⟨false, 2034082940270651454⟩⟩ ⟨⟨false, 14950790733038913⟩, ⟨false, 14950790733038913⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S09G0B0.highPanels))) = []))))))
    supCol3N20To24S09G0B0_fin

private theorem supCol3N20To24S09G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨93, 80⟩ ⟨747, 640⟩ ⟨3, 1⟩ ⟨189260443, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2436687743341817708⟩ supCol3N20To24S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S09G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S09G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip09_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip09_head supCol3N20To24Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S09G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip10_dbase :
    computeStripDBaseHi supCol3N20To24Strip10.rhoLo supCol3N20To24Strip10.rhoHi supCol3N20To24Strip10.R
      supCol3N20To24Strip10.bRhoHiHi supCol3N20To24Strip10.bRhoLoHi supCol3N20To24Strip10.sRhoLo = some ⟨false, 2440422435406414300⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip10_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip10 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S10G0_head :
    checkSupportHGroupHeader ⟨75, 64⟩ supCol3N20To24S10G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S10G0B0_bds :
    computeSubcellBounds ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ ⟨236213511, 250000000⟩ ⟨false, 2440422435406414300⟩
      ⟨85333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S10G0B0 =
      some (⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩, ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩, ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩, ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S10G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c
      ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11672318615400165⟩, ⟨false, 100796548428006351⟩), (⟨false, 11566312873169951⟩, ⟨false, 98691444637260904⟩), (⟨false, 11451864160044912⟩, ⟨false, 96699323052334374⟩), (⟨false, 11331196100604515⟩, ⟨false, 94811627629487395⟩), (⟨false, 11206161163149479⟩, ⟨false, 93021458793109323⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S10G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c
      ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S10G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1779386815117925⟩, ⟨false, 1362397649687472⟩), (⟨false, 1552637709584803⟩, ⟨false, 1137641576276316⟩), (⟨false, 1354319344171842⟩, ⟨false, 951234299927051⟩), (⟨false, 1181090727947235⟩, ⟨false, 796399855510832⟩), (⟨false, 1029923299080933⟩, ⟨false, 667602133957450⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S10G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c
      ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S10G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨2997, 4096⟩, [⟨false, 256451471558563⟩, ⟨false, 198826046655255⟩, ⟨false, 154668340868091⟩, ⟨false, 120688793026629⟩, ⟨false, 94411131431676⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S10G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c
      ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S10G0B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6161852317661467⟩, ⟨false, 5878150508527724⟩, ⟨false, 5619418789544422⟩, ⟨false, 5384135023813898⟩, ⟨false, 5168292251282246⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ ⟨236213511, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨85333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11672318615400165⟩, ⟨false, 100796548428006351⟩), (⟨false, 11566312873169951⟩, ⟨false, 98691444637260904⟩), (⟨false, 11451864160044912⟩, ⟨false, 96699323052334374⟩), (⟨false, 11331196100604515⟩, ⟨false, 94811627629487395⟩), (⟨false, 11206161163149479⟩, ⟨false, 93021458793109323⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1779386815117925⟩, ⟨false, 1362397649687472⟩), (⟨false, 1552637709584803⟩, ⟨false, 1137641576276316⟩), (⟨false, 1354319344171842⟩, ⟨false, 951234299927051⟩), (⟨false, 1181090727947235⟩, ⟨false, 796399855510832⟩), (⟨false, 1029923299080933⟩, ⟨false, 667602133957450⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨2997, 4096⟩, [⟨false, 256451471558563⟩, ⟨false, 198826046655255⟩, ⟨false, 154668340868091⟩, ⟨false, 120688793026629⟩, ⟨false, 94411131431676⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6161852317661467⟩, ⟨false, 5878150508527724⟩, ⟨false, 5619418789544422⟩, ⟨false, 5384135023813898⟩, ⟨false, 5168292251282246⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S10G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ ⟨236213511, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2440422435406414300⟩ ⟨85333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S10G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S10G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S10G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S10G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 133203028171976173⟩, ⟨false, 133203028171976173⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S10G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S10G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S10G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ supCol3N20To24S10G0B0.c ⟨⟨false, 2440422435406414300⟩, ⟨false, 2440422435406414300⟩⟩ ⟨⟨false, 2058788401083655317⟩, ⟨false, 2058788401083655317⟩⟩ ⟨⟨false, 15389639835224308⟩, ⟨false, 15389639835224308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S10G0B0.highPanels))) = []))))))
    supCol3N20To24S10G0B0_fin

private theorem supCol3N20To24S10G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨747, 640⟩ ⟨75, 64⟩ ⟨3, 1⟩ ⟨236213511, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2440422435406414300⟩ supCol3N20To24S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S10G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S10G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip10_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip10_head supCol3N20To24Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S10G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S10G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip11_dbase :
    computeStripDBaseHi supCol3N20To24Strip11.rhoLo supCol3N20To24Strip11.rhoHi supCol3N20To24Strip11.R
      supCol3N20To24Strip11.bRhoHiHi supCol3N20To24Strip11.bRhoLoHi supCol3N20To24Strip11.sRhoLo = some ⟨false, 2447902407966705796⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip11_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip11 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S11G0_head :
    checkSupportHGroupHeader ⟨189, 160⟩ supCol3N20To24S11G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S11G0B0_bds :
    computeSubcellBounds ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ ⟨470983443, 500000000⟩ ⟨false, 2447902407966705796⟩
      ⟨5291, 6250⟩ ⟨1, 1⟩ supCol3N20To24S11G0B0 =
      some (⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩, ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩, ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩, ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S11G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c
      ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11990749743213884⟩, ⟨false, 100796548428006351⟩), (⟨false, 11882229880772751⟩, ⟨false, 98691444637260904⟩), (⟨false, 11765010394254216⟩, ⟨false, 96699323052334374⟩), (⟨false, 11641376244661605⟩, ⟨false, 94811627629487395⟩), (⟨false, 11513231329751291⟩, ⟨false, 93021458793109323⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S11G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c
      ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S11G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1732049412134828⟩, ⟨false, 1337024503734405⟩), (⟨false, 1501814455984696⟩, ⟨false, 1113405616127937⟩), (⟨false, 1301153003166428⟩, ⟨false, 928231494833904⟩), (⟨false, 1126570717054727⟩, ⟨false, 774692962308824⟩), (⟨false, 974894906440537⟩, ⟨false, 647225351732774⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S11G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c
      ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S11G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨2991, 4096⟩, [⟨false, 301871128726492⟩, ⟨false, 234810448946225⟩, ⟨false, 183115731532320⟩, ⟨false, 143165314403657⟩, ⟨false, 112168367083042⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S11G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c
      ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S11G0B0.highPanels =
      [some ⟨⟨2991, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6357718166864512⟩, ⟨false, 6062652569993437⟩, ⟨false, 5793641998843730⟩, ⟨false, 5548924763018738⟩, ⟨false, 5324529881775579⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ ⟨470983443, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨5291, 6250⟩ ⟨1, 1⟩ supCol3N20To24S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 11990749743213884⟩, ⟨false, 100796548428006351⟩), (⟨false, 11882229880772751⟩, ⟨false, 98691444637260904⟩), (⟨false, 11765010394254216⟩, ⟨false, 96699323052334374⟩), (⟨false, 11641376244661605⟩, ⟨false, 94811627629487395⟩), (⟨false, 11513231329751291⟩, ⟨false, 93021458793109323⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1732049412134828⟩, ⟨false, 1337024503734405⟩), (⟨false, 1501814455984696⟩, ⟨false, 1113405616127937⟩), (⟨false, 1301153003166428⟩, ⟨false, 928231494833904⟩), (⟨false, 1126570717054727⟩, ⟨false, 774692962308824⟩), (⟨false, 974894906440537⟩, ⟨false, 647225351732774⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨2991, 4096⟩, [⟨false, 301871128726492⟩, ⟨false, 234810448946225⟩, ⟨false, 183115731532320⟩, ⟨false, 143165314403657⟩, ⟨false, 112168367083042⟩]⟩,
      some ⟨⟨2991, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6357718166864512⟩, ⟨false, 6062652569993437⟩, ⟨false, 5793641998843730⟩, ⟨false, 5548924763018738⟩, ⟨false, 5324529881775579⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S11G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ ⟨470983443, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2447902407966705796⟩ ⟨5291, 6250⟩ ⟨1, 1⟩ supCol3N20To24S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S11G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S11G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S11G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S11G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 136962506464889669⟩, ⟨false, 136962506464889669⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S11G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S11G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S11G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ supCol3N20To24S11G0B0.c ⟨⟨false, 2447902407966705796⟩, ⟨false, 2447902407966705796⟩⟩ ⟨⟨false, 2108199322709663047⟩, ⟨false, 2108199322709663047⟩⟩ ⟨⟨false, 16270603074180476⟩, ⟨false, 16270603074180476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S11G0B0.highPanels))) = []))))))
    supCol3N20To24S11G0B0_fin

private theorem supCol3N20To24S11G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨75, 64⟩ ⟨189, 160⟩ ⟨3, 1⟩ ⟨470983443, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2447902407966705796⟩ supCol3N20To24S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S11G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S11G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip11_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip11_head supCol3N20To24Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S11G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip12_dbase :
    computeStripDBaseHi supCol3N20To24Strip12.rhoLo supCol3N20To24Strip12.rhoHi supCol3N20To24Strip12.R
      supCol3N20To24Strip12.bRhoHiHi supCol3N20To24Strip12.bRhoLoHi supCol3N20To24Strip12.sRhoLo = some ⟨false, 2455396454239804027⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip12_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip12 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S12G0_head :
    checkSupportHGroupHeader ⟨381, 320⟩ supCol3N20To24S12G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S12G0B0_bds :
    computeSubcellBounds ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ ⟨187818387, 200000000⟩ ⟨false, 2455396454239804027⟩
      ⟨83989, 100000⟩ ⟨1, 1⟩ supCol3N20To24S12G0B0 =
      some (⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩, ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩, ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩, ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S12G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c
      ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 12216516280643769⟩, ⟨false, 101534394035368467⟩), (⟨false, 12112536974585137⟩, ⟨false, 99424286475712752⟩), (⟨false, 11999073203638397⟩, ⟨false, 97426502731151802⟩), (⟨false, 11878480465948348⟩, ⟨false, 95532627570590195⟩), (⟨false, 11752729100975513⟩, ⟨false, 93735490459197982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S12G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c
      ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S12G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1940295478550948⟩, ⟨false, 1448385944616627⟩), (⟨false, 1697661015327184⟩, ⟨false, 1212568842646841⟩), (⟨false, 1484780505064476⟩, ⟨false, 1016473405813646⟩), (⟨false, 1298266743945771⟩, ⟨false, 853169292987867⟩), (⟨false, 1135027387527636⟩, ⟨false, 716978489384104⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S12G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c
      ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S12G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3003, 4096⟩, [⟨false, 348335282715176⟩, ⟨false, 272491737094307⟩, ⟨false, 213715527000564⟩, ⟨false, 168005508569146⟩, ⟨false, 132350346947990⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S12G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c
      ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S12G0B0.highPanels =
      [some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6013823945145627⟩, ⟨false, 5730673880982504⟩, ⟨false, 5472572500371639⟩, ⟨false, 5237458824687566⟩, ⟨false, 5022365170237499⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ ⟨187818387, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83989, 100000⟩ ⟨1, 1⟩ supCol3N20To24S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 12216516280643769⟩, ⟨false, 101534394035368467⟩), (⟨false, 12112536974585137⟩, ⟨false, 99424286475712752⟩), (⟨false, 11999073203638397⟩, ⟨false, 97426502731151802⟩), (⟨false, 11878480465948348⟩, ⟨false, 95532627570590195⟩), (⟨false, 11752729100975513⟩, ⟨false, 93735490459197982⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1940295478550948⟩, ⟨false, 1448385944616627⟩), (⟨false, 1697661015327184⟩, ⟨false, 1212568842646841⟩), (⟨false, 1484780505064476⟩, ⟨false, 1016473405813646⟩), (⟨false, 1298266743945771⟩, ⟨false, 853169292987867⟩), (⟨false, 1135027387527636⟩, ⟨false, 716978489384104⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3003, 4096⟩, [⟨false, 348335282715176⟩, ⟨false, 272491737094307⟩, ⟨false, 213715527000564⟩, ⟨false, 168005508569146⟩, ⟨false, 132350346947990⟩]⟩,
      some ⟨⟨3003, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6013823945145627⟩, ⟨false, 5730673880982504⟩, ⟨false, 5472572500371639⟩, ⟨false, 5237458824687566⟩, ⟨false, 5022365170237499⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S12G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ ⟨187818387, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2455396454239804027⟩ ⟨83989, 100000⟩ ⟨1, 1⟩ supCol3N20To24S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S12G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S12G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S12G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S12G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 140639389669795351⟩, ⟨false, 140639389669795351⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S12G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S12G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S12G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ supCol3N20To24S12G0B0.c ⟨⟨false, 2455396454239804027⟩, ⟨false, 2455396454239804027⟩⟩ ⟨⟨false, 2157610244335670773⟩, ⟨false, 2157610244335670773⟩⟩ ⟨⟨false, 17155927656529786⟩, ⟨false, 17155927656529786⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S12G0B0.highPanels))) = []))))))
    supCol3N20To24S12G0B0_fin

private theorem supCol3N20To24S12G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨189, 160⟩ ⟨381, 320⟩ ⟨3, 1⟩ ⟨187818387, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2455396454239804027⟩ supCol3N20To24S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S12G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S12G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip12_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip12_head supCol3N20To24Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S12G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supCol3N20To24Strip13_dbase :
    computeStripDBaseHi supCol3N20To24Strip13.rhoLo supCol3N20To24Strip13.rhoHi supCol3N20To24Strip13.R
      supCol3N20To24Strip13.bRhoHiHi supCol3N20To24Strip13.bRhoLoHi supCol3N20To24Strip13.sRhoLo = some ⟨false, 2462904525803005801⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24Strip13_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip13 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S13G0_head :
    checkSupportHGroupHeader ⟨6, 5⟩ supCol3N20To24S13G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S13G0B0_bds :
    computeSubcellBounds ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ ⟨936229149, 1000000000⟩ ⟨false, 2462904525803005801⟩
      ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S13G0B0 =
      some (⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩, ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩, ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩, ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S13G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S13G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 12518255477221307⟩, ⟨false, 101534394035368467⟩), (⟨false, 12412089315349814⟩, ⟨false, 99424286475712752⟩), (⟨false, 12296178508140364⟩, ⟨false, 97426502731151802⟩), (⟨false, 12172937290591802⟩, ⟨false, 95532627570590195⟩), (⟨false, 12044385463380840⟩, ⟨false, 93735490459197982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S13G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S13G0B0.lowPanels =
      [some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1989049438486758⟩, ⟨false, 1448385944616627⟩), (⟨false, 1740543425541864⟩, ⟨false, 1212568842646841⟩), (⟨false, 1522479619059049⟩, ⟨false, 1016473405813646⟩), (⟨false, 1331397968866489⟩, ⟨false, 853169292987867⟩), (⟨false, 1164138396815621⟩, ⟨false, 716978489384104⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S13G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N20To24S13G0B0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨2997, 4096⟩, [⟨false, 428109291882361⟩, ⟨false, 337388322198689⟩, ⟨false, 266478636830434⟩, ⟨false, 210821693499048⟩, ⟨false, 167058321004748⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S13G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c
      ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N20To24S13G0B0.highPanels =
      [some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6458960592482736⟩, ⟨false, 6178829186175557⟩, ⟨false, 5924713184580916⟩, ⟨false, 5694241452037604⟩, ⟨false, 5484717722521510⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N20To24S13G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S13G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4701, 25600⟩, [(⟨false, 12518255477221307⟩, ⟨false, 101534394035368467⟩), (⟨false, 12412089315349814⟩, ⟨false, 99424286475712752⟩), (⟨false, 12296178508140364⟩, ⟨false, 97426502731151802⟩), (⟨false, 12172937290591802⟩, ⟨false, 95532627570590195⟩), (⟨false, 12044385463380840⟩, ⟨false, 93735490459197982⟩)]⟩,
      some ⟨⟨4701, 25600⟩, ⟨13, 50⟩, [(⟨false, 1989049438486758⟩, ⟨false, 1448385944616627⟩), (⟨false, 1740543425541864⟩, ⟨false, 1212568842646841⟩), (⟨false, 1522479619059049⟩, ⟨false, 1016473405813646⟩), (⟨false, 1331397968866489⟩, ⟨false, 853169292987867⟩), (⟨false, 1164138396815621⟩, ⟨false, 716978489384104⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨2997, 4096⟩, [⟨false, 428109291882361⟩, ⟨false, 337388322198689⟩, ⟨false, 266478636830434⟩, ⟨false, 210821693499048⟩, ⟨false, 167058321004748⟩]⟩,
      some ⟨⟨2997, 4096⟩, ⟨1023, 1024⟩, [⟨false, 6458960592482736⟩, ⟨false, 6178829186175557⟩, ⟨false, 5924713184580916⟩, ⟨false, 5694241452037604⟩, ⟨false, 5484717722521510⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N20To24S13G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ ⟨83333, 100000⟩ ⟨1, 1⟩ supCol3N20To24S13G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N20To24S13G0B0_bds supCol3N20To24Sl01_a0_eq supCol3N20To24Sl01_endN_eq supCol3N20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S13G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S13G0B0.lowPanels)) (congrArg₂ List.append supCol3N20To24S13G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 144240031341313320⟩, ⟨false, 144240031341313320⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S13G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N20To24S13G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S13G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N20To24S13G0B0.highPanels)) (congrArg₂ List.append supCol3N20To24S13G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ supCol3N20To24S13G0B0.c ⟨⟨false, 2462904525803005801⟩, ⟨false, 2462904525803005801⟩⟩ ⟨⟨false, 2207021165961678503⟩, ⟨false, 2207021165961678503⟩⟩ ⟨⟨false, 18045622844408423⟩, ⟨false, 18045622844408423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N20To24S13G0B0.highPanels))) = []))))))
    supCol3N20To24S13G0B0_fin

private theorem supCol3N20To24S13G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨381, 320⟩ ⟨6, 5⟩ ⟨3, 1⟩ ⟨936229149, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2462904525803005801⟩ supCol3N20To24S13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N20To24S13G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N20To24S13G0B0] at hsc
  cases hsc with
  | head => exact supCol3N20To24S13G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N20To24Strip13_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N20To24Strip13 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N20To24Strip13_head supCol3N20To24Strip13_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N20To24S13G0] at hgrp
  cases hgrp with
  | head => exact supCol3N20To24S13G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
