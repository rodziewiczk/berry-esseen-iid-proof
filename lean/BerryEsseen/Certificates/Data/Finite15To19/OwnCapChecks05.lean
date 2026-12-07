module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapData

@[expose] public section

namespace BerryEsseen.Data.Finite15To19

private theorem supOwnCap15To19_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap15To19_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnCap15To19_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40_dbase :
    computeStripDBaseHi supOwnB0_40Strip.rhoLo supOwnB0_40Strip.rhoHi supOwnB0_40Strip.R
      supOwnB0_40Strip.bRhoHiHi supOwnB0_40Strip.bRhoLoHi supOwnB0_40Strip.sRhoLo = some ⟨false, 2379623903847595358⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_40Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_40G0_head :
    checkSupportHGroupHeader ⟨219, 200⟩ supOwnB0_40G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_40B0_bds :
    computeSubcellBounds ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ ⟨242248681, 250000000⟩ ⟨false, 2379623903847595358⟩ ⟨22831, 25000⟩ ⟨1, 1⟩ supOwnB0_40B0 =
      some (⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩, ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩, ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩, ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_40B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 72238112012909⟩, ⟨false, 26922934901385721⟩), (⟨false, 76917727623012⟩, ⟨false, 26895479030130051⟩), (⟨false, 81580629271221⟩, ⟨false, 26868071313314288⟩), (⟨false, 86226872314469⟩, ⟨false, 26840711651531366⟩), (⟨false, 90856511928885⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_40B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5136450360117116⟩, ⟨false, 71051494892337873⟩), (⟨false, 5262846898210808⟩, ⟨false, 69351699169401412⟩), (⟨false, 5373524546691878⟩, ⟨false, 67716493202414355⟩), (⟨false, 5469808080232097⟩, ⟨false, 66142864298708651⟩), (⟨false, 5552940036478236⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_40B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4078524154331797⟩, ⟨false, 10970213446367635⟩), (⟨false, 3880014856850899⟩, ⟨false, 9866675145805611⟩), (⟨false, 3679105307033693⟩, ⟨false, 8878905893198772⟩), (⟨false, 3478738349976097⟩, ⟨false, 7994246461656374⟩), (⟨false, 3281198892658926⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_40B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1888516951254250⟩, ⟨false, 2354656356083646⟩), (⟨false, 1624980696835920⟩, ⟨false, 1926163293723454⟩), (⟨false, 1394426992646270⟩, ⟨false, 1577128279802553⟩), (⟨false, 1193847953008544⟩, ⟨false, 1292527219318846⟩), (⟨false, 1020143522962446⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_40B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 473546952756220⟩, ⟨false, 314472891415776⟩), (⟨false, 357550135455087⟩, ⟨false, 226880612878071⟩), (⟨false, 269182044735478⟩, ⟨false, 163912709000205⟩), (⟨false, 202141282876784⟩, ⟨false, 118579255003646⟩), (⟨false, 151513712833692⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_40B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 13362861129761⟩, ⟨false, 7754982577252⟩, ⟨false, 4515133676372⟩, ⟨false, 2636507523916⟩, ⟨false, 1543605156188⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_40B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 7159521126⟩, ⟨false, 2501738301⟩, ⟨false, 877556030⟩, ⟨false, 308987242⟩, ⟨false, 109192457⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_40B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 83833273279⟩, ⟨false, 38476892571⟩, ⟨false, 18022648036⟩, ⟨false, 8619621512⟩, ⟨false, 4209149698⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c
      ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_40B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10405983762387621⟩, ⟨false, 9830501043307858⟩, ⟨false, 9323437548724105⟩, ⟨false, 8873183047311662⟩, ⟨false, 8471543188908014⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_40B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ ⟨242248681, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨22831, 25000⟩ ⟨1, 1⟩ supOwnB0_40B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 72238112012909⟩, ⟨false, 26922934901385721⟩), (⟨false, 76917727623012⟩, ⟨false, 26895479030130051⟩), (⟨false, 81580629271221⟩, ⟨false, 26868071313314288⟩), (⟨false, 86226872314469⟩, ⟨false, 26840711651531366⟩), (⟨false, 90856511928885⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5136450360117116⟩, ⟨false, 71051494892337873⟩), (⟨false, 5262846898210808⟩, ⟨false, 69351699169401412⟩), (⟨false, 5373524546691878⟩, ⟨false, 67716493202414355⟩), (⟨false, 5469808080232097⟩, ⟨false, 66142864298708651⟩), (⟨false, 5552940036478236⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4078524154331797⟩, ⟨false, 10970213446367635⟩), (⟨false, 3880014856850899⟩, ⟨false, 9866675145805611⟩), (⟨false, 3679105307033693⟩, ⟨false, 8878905893198772⟩), (⟨false, 3478738349976097⟩, ⟨false, 7994246461656374⟩), (⟨false, 3281198892658926⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1888516951254250⟩, ⟨false, 2354656356083646⟩), (⟨false, 1624980696835920⟩, ⟨false, 1926163293723454⟩), (⟨false, 1394426992646270⟩, ⟨false, 1577128279802553⟩), (⟨false, 1193847953008544⟩, ⟨false, 1292527219318846⟩), (⟨false, 1020143522962446⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 473546952756220⟩, ⟨false, 314472891415776⟩), (⟨false, 357550135455087⟩, ⟨false, 226880612878071⟩), (⟨false, 269182044735478⟩, ⟨false, 163912709000205⟩), (⟨false, 202141282876784⟩, ⟨false, 118579255003646⟩), (⟨false, 151513712833692⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 13362861129761⟩, ⟨false, 7754982577252⟩, ⟨false, 4515133676372⟩, ⟨false, 2636507523916⟩, ⟨false, 1543605156188⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 7159521126⟩, ⟨false, 2501738301⟩, ⟨false, 877556030⟩, ⟨false, 308987242⟩, ⟨false, 109192457⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 83833273279⟩, ⟨false, 38476892571⟩, ⟨false, 18022648036⟩, ⟨false, 8619621512⟩, ⟨false, 4209149698⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10405983762387621⟩, ⟨false, 9830501043307858⟩, ⟨false, 9323437548724105⟩, ⟨false, 8873183047311662⟩, ⟨false, 8471543188908014⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_40B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ ⟨242248681, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2379623903847595358⟩ ⟨22831, 25000⟩ ⟨1, 1⟩ supOwnB0_40B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_40B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_40B0.lowPanels) (congrArg₂ List.append supOwnB0_40B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_40B0.lowPanels) (congrArg₂ List.append supOwnB0_40B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_40B0.lowPanels) (congrArg₂ List.append supOwnB0_40B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_40B0.lowPanels) (congrArg₂ List.append supOwnB0_40B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_40B0.lowPanels) (congrArg₂ List.append supOwnB0_40B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 97993472099221308⟩, ⟨false, 97993472099221308⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_40B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_40B0.highPanels) (congrArg₂ List.append supOwnB0_40B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_40B0.highPanels) (congrArg₂ List.append supOwnB0_40B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_40B0.highPanels) (congrArg₂ List.append supOwnB0_40B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_40B0.highPanels) (congrArg₂ List.append supOwnB0_40B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ supOwnB0_40B0.c ⟨⟨false, 2379623903847595358⟩, ⟨false, 2379623903847595358⟩⟩ ⟨⟨false, 1653618843750391951⟩, ⟨false, 1653618843750391951⟩⟩ ⟨⟨false, 8329032406534432⟩, ⟨false, 8329032406534432⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_40B0.highPanels)) = [])))))))))
    supOwnB0_40B0_fin

private theorem supOwnB0_40G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨109, 100⟩ ⟨219, 200⟩ ⟨3, 1⟩ ⟨242248681, 250000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2379623903847595358⟩ supOwnB0_40G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_40G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_40B0] at hsc
  cases hsc with
  | head => exact supOwnB0_40B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_40Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_40Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_40_head supOwnB0_40_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_40G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_40G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_41_dbase :
    computeStripDBaseHi supOwnB0_41Strip.rhoLo supOwnB0_41Strip.rhoHi supOwnB0_41Strip.R
      supOwnB0_41Strip.bRhoHiHi supOwnB0_41Strip.bRhoLoHi supOwnB0_41Strip.sRhoLo = some ⟨false, 2383548870618547751⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_41Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_41G0_head :
    checkSupportHGroupHeader ⟨11, 10⟩ supOwnB0_41G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_41B0_bds :
    computeSubcellBounds ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ ⟨96739909, 100000000⟩ ⟨false, 2383548870618547751⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ supOwnB0_41B0 =
      some (⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩, ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩, ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩, ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_41B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 74159017993915⟩, ⟨false, 26922934901385721⟩), (⟨false, 78963072881510⟩, ⟨false, 26895479030130051⟩), (⟨false, 83749969628009⟩, ⟨false, 26868071313314288⟩), (⟨false, 88519765061579⟩, ⟨false, 26840711651531366⟩), (⟨false, 93272515824781⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_41B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5264043893190907⟩, ⟨false, 71051494892337873⟩), (⟨false, 5393677576630831⟩, ⟨false, 69351699169401412⟩), (⟨false, 5507205041171393⟩, ⟨false, 67716493202414355⟩), (⟨false, 5605984113990446⟩, ⟨false, 66142864298708651⟩), (⟨false, 5691286813937273⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_41B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4168942375097760⟩, ⟨false, 10970213446367635⟩), (⟨false, 3966130220729158⟩, ⟨false, 9866675145805611⟩), (⟨false, 3760851785648933⟩, ⟨false, 8878905893198772⟩), (⟨false, 3556115673076326⟩, ⟨false, 7994246461656374⟩), (⟨false, 3354258200613776⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_41B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1925579168898485⟩, ⟨false, 2354656356083646⟩), (⟨false, 1656903228246944⟩, ⟨false, 1926163293723454⟩), (⟨false, 1421842433176125⟩, ⟨false, 1577128279802553⟩), (⟨false, 1217334313498543⟩, ⟨false, 1292527219318846⟩), (⟨false, 1040221369041751⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_41B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 484150473231142⟩, ⟨false, 314472891415776⟩), (⟨false, 365545179528733⟩, ⟨false, 226880612878071⟩), (⟨false, 275130726019310⟩, ⟨false, 163912709000205⟩), (⟨false, 206580326628796⟩, ⟨false, 118579255003646⟩), (⟨false, 154817233509987⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_41B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 13748243389815⟩, ⟨false, 7989503748307⟩, ⟨false, 4658028845303⟩, ⟨false, 2723670737367⟩, ⟨false, 1596824677885⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_41B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 9015644323⟩, ⟨false, 3183864315⟩, ⟨false, 1128172128⟩, ⟨false, 401082288⟩, ⟨false, 143053933⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_41B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 98523318711⟩, ⟨false, 45480039773⟩, ⟨false, 21404778329⟩, ⟨false, 10277070273⟩, ⟨false, 5034535596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c
      ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_41B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10704086423670905⟩, ⟨false, 10113120736498214⟩, ⟨false, 9592553062756163⟩, ⟨false, 9130473250469594⟩, ⟨false, 8718104921545357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_41B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ ⟨96739909, 100000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ supOwnB0_41B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 74159017993915⟩, ⟨false, 26922934901385721⟩), (⟨false, 78963072881510⟩, ⟨false, 26895479030130051⟩), (⟨false, 83749969628009⟩, ⟨false, 26868071313314288⟩), (⟨false, 88519765061579⟩, ⟨false, 26840711651531366⟩), (⟨false, 93272515824781⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5264043893190907⟩, ⟨false, 71051494892337873⟩), (⟨false, 5393677576630831⟩, ⟨false, 69351699169401412⟩), (⟨false, 5507205041171393⟩, ⟨false, 67716493202414355⟩), (⟨false, 5605984113990446⟩, ⟨false, 66142864298708651⟩), (⟨false, 5691286813937273⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 4168942375097760⟩, ⟨false, 10970213446367635⟩), (⟨false, 3966130220729158⟩, ⟨false, 9866675145805611⟩), (⟨false, 3760851785648933⟩, ⟨false, 8878905893198772⟩), (⟨false, 3556115673076326⟩, ⟨false, 7994246461656374⟩), (⟨false, 3354258200613776⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1925579168898485⟩, ⟨false, 2354656356083646⟩), (⟨false, 1656903228246944⟩, ⟨false, 1926163293723454⟩), (⟨false, 1421842433176125⟩, ⟨false, 1577128279802553⟩), (⟨false, 1217334313498543⟩, ⟨false, 1292527219318846⟩), (⟨false, 1040221369041751⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 484150473231142⟩, ⟨false, 314472891415776⟩), (⟨false, 365545179528733⟩, ⟨false, 226880612878071⟩), (⟨false, 275130726019310⟩, ⟨false, 163912709000205⟩), (⟨false, 206580326628796⟩, ⟨false, 118579255003646⟩), (⟨false, 154817233509987⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 13748243389815⟩, ⟨false, 7989503748307⟩, ⟨false, 4658028845303⟩, ⟨false, 2723670737367⟩, ⟨false, 1596824677885⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 9015644323⟩, ⟨false, 3183864315⟩, ⟨false, 1128172128⟩, ⟨false, 401082288⟩, ⟨false, 143053933⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 98523318711⟩, ⟨false, 45480039773⟩, ⟨false, 21404778329⟩, ⟨false, 10277070273⟩, ⟨false, 5034535596⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10704086423670905⟩, ⟨false, 10113120736498214⟩, ⟨false, 9592553062756163⟩, ⟨false, 9130473250469594⟩, ⟨false, 8718104921545357⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_41B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ ⟨96739909, 100000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2383548870618547751⟩ ⟨90909, 100000⟩ ⟨1, 1⟩ supOwnB0_41B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_41B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_41B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_41B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_41B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_41B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_41B0.lowPanels) (congrArg₂ List.append supOwnB0_41B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 100608321174424934⟩, ⟨false, 100608321174424934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_41B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_41B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_41B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_41B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_41B0.highPanels) (congrArg₂ List.append supOwnB0_41B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ supOwnB0_41B0.c ⟨⟨false, 2383548870618547751⟩, ⟨false, 2383548870618547751⟩⟩ ⟨⟨false, 1679971335284262740⟩, ⟨false, 1679971335284262740⟩⟩ ⟨⟨false, 8779465253350369⟩, ⟨false, 8779465253350369⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_41B0.highPanels)) = [])))))))))
    supOwnB0_41B0_fin

private theorem supOwnB0_41G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨219, 200⟩ ⟨11, 10⟩ ⟨3, 1⟩ ⟨96739909, 100000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2383548870618547751⟩ supOwnB0_41G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_41G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_41B0] at hsc
  cases hsc with
  | head => exact supOwnB0_41B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_41Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_41Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_41_head supOwnB0_41_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_41G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_41G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_00_dbase :
    computeStripDBaseHi supOwnBN_00Strip.rhoLo supOwnBN_00Strip.rhoHi supOwnBN_00Strip.R
      supOwnBN_00Strip.bRhoHiHi supOwnBN_00Strip.bRhoLoHi supOwnBN_00Strip.sRhoLo = some ⟨false, 2385512901224683131⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_00Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00G0_head :
    checkSupportHGroupHeader ⟨441, 400⟩ supOwnBN_00G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00B0_bds :
    computeSubcellBounds ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ ⟨193320523, 200000000⟩ ⟨false, 2385512901224683131⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ supOwnBN_00B0 =
      some (⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩, ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩, ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩, ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_00B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70889237119371⟩, ⟨false, 26938744586605051⟩), (⟨false, 75486568288304⟩, ⟨false, 26912313676793117⟩), (⟨false, 80068111241626⟩, ⟨false, 26885927356667672⟩), (⟨false, 84633916266114⟩, ⟨false, 26859585537696742⟩), (⟨false, 89184033490651⟩, ⟨false, 26833288131537691⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_00B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5128860389678011⟩, ⟨false, 72059407852419770⟩), (⟨false, 5262258006049219⟩, ⟨false, 70386431579469979⟩), (⟨false, 5380094167912509⟩, ⟨false, 68774972963129004⟩), (⟨false, 5483634971254588⟩, ⟨false, 67222281438694304⟩), (⟨false, 5574055167765363⟩, ⟨false, 65725651534275028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_00B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3833881093861505⟩, ⟨false, 10982522510126047⟩), (⟨false, 3678109594701313⟩, ⟨false, 9943255244193164⟩), (⟨false, 3516454505629258⟩, ⟨false, 9005827020509321⟩), (⟨false, 3351761488312583⟩, ⟨false, 8159909570344819⟩), (⟨false, 3186329943380652⟩, ⟨false, 7396256731993750⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_00B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2157821248658934⟩, ⟨false, 3058132266664764⟩), (⟨false, 1904130787308565⟩, ⟨false, 2557721250034137⟩), (⟨false, 1675055730381231⟩, ⟨false, 2140615359806696⟩), (⟨false, 1469614427255894⟩, ⟨false, 1792700628892650⟩), (⟨false, 1286405393708981⟩, ⟨false, 1502296770625019⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_00B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 739958865762837⟩, ⟨false, 593793585740231⟩), (⟨false, 585098304857182⟩, ⟨false, 448151723213917⟩), (⟨false, 461338896233540⟩, ⟨false, 338564320771333⟩), (⟨false, 362880842417849⟩, ⟨false, 256019958582642⟩), (⟨false, 284847130467605⟩, ⟨false, 193781721619229⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_00B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 62619269932735⟩, ⟨false, 39782786935977⟩, ⟨false, 25352854760312⟩, ⟨false, 16202131180780⟩, ⟨false, 10380497821394⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_00B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 33910157977⟩, ⟨false, 13403647792⟩, ⟨false, 5323766385⟩, ⟨false, 2123914692⟩, ⟨false, 850769071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_00B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 54664585207⟩, ⟨false, 24299764822⟩, ⟨false, 11069925702⟩, ⟨false, 5170595760⟩, ⟨false, 2475051071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c
      ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_00B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8415206707496105⟩, ⟨false, 7896968444618647⟩, ⟨false, 7442384194547223⟩, ⟨false, 7039740190385562⟩, ⟨false, 6680565138313100⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_00B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ ⟨193320523, 200000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ supOwnBN_00B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70889237119371⟩, ⟨false, 26938744586605051⟩), (⟨false, 75486568288304⟩, ⟨false, 26912313676793117⟩), (⟨false, 80068111241626⟩, ⟨false, 26885927356667672⟩), (⟨false, 84633916266114⟩, ⟨false, 26859585537696742⟩), (⟨false, 89184033490651⟩, ⟨false, 26833288131537691⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5128860389678011⟩, ⟨false, 72059407852419770⟩), (⟨false, 5262258006049219⟩, ⟨false, 70386431579469979⟩), (⟨false, 5380094167912509⟩, ⟨false, 68774972963129004⟩), (⟨false, 5483634971254588⟩, ⟨false, 67222281438694304⟩), (⟨false, 5574055167765363⟩, ⟨false, 65725651534275028⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3833881093861505⟩, ⟨false, 10982522510126047⟩), (⟨false, 3678109594701313⟩, ⟨false, 9943255244193164⟩), (⟨false, 3516454505629258⟩, ⟨false, 9005827020509321⟩), (⟨false, 3351761488312583⟩, ⟨false, 8159909570344819⟩), (⟨false, 3186329943380652⟩, ⟨false, 7396256731993750⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2157821248658934⟩, ⟨false, 3058132266664764⟩), (⟨false, 1904130787308565⟩, ⟨false, 2557721250034137⟩), (⟨false, 1675055730381231⟩, ⟨false, 2140615359806696⟩), (⟨false, 1469614427255894⟩, ⟨false, 1792700628892650⟩), (⟨false, 1286405393708981⟩, ⟨false, 1502296770625019⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 739958865762837⟩, ⟨false, 593793585740231⟩), (⟨false, 585098304857182⟩, ⟨false, 448151723213917⟩), (⟨false, 461338896233540⟩, ⟨false, 338564320771333⟩), (⟨false, 362880842417849⟩, ⟨false, 256019958582642⟩), (⟨false, 284847130467605⟩, ⟨false, 193781721619229⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 62619269932735⟩, ⟨false, 39782786935977⟩, ⟨false, 25352854760312⟩, ⟨false, 16202131180780⟩, ⟨false, 10380497821394⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 33910157977⟩, ⟨false, 13403647792⟩, ⟨false, 5323766385⟩, ⟨false, 2123914692⟩, ⟨false, 850769071⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 54664585207⟩, ⟨false, 24299764822⟩, ⟨false, 11069925702⟩, ⟨false, 5170595760⟩, ⟨false, 2475051071⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8415206707496105⟩, ⟨false, 7896968444618647⟩, ⟨false, 7442384194547223⟩, ⟨false, 7039740190385562⟩, ⟨false, 6680565138313100⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_00B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ ⟨193320523, 200000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2385512901224683131⟩ ⟨45351, 50000⟩ ⟨1, 1⟩ supOwnBN_00B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_00B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_00B0.lowPanels) (congrArg₂ List.append supOwnBN_00B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 101893165404693312⟩, ⟨false, 101893165404693312⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_00B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_00B0.highPanels) (congrArg₂ List.append supOwnBN_00B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ supOwnBN_00B0.c ⟨⟨false, 2385512901224683131⟩, ⟨false, 2385512901224683131⟩⟩ ⟨⟨false, 1693147581051198137⟩, ⟨false, 1693147581051198137⟩⟩ ⟨⟨false, 9005137916764409⟩, ⟨false, 9005137916764409⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_00B0.highPanels)) = [])))))))))
    supOwnBN_00B0_fin

private theorem supOwnBN_00G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨11, 10⟩ ⟨441, 400⟩ ⟨3, 1⟩ ⟨193320523, 200000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2385512901224683131⟩ supOwnBN_00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_00G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_00B0] at hsc
  cases hsc with
  | head => exact supOwnBN_00B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_00Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_00Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_00_head supOwnBN_00_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_00G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_01_dbase :
    computeStripDBaseHi supOwnBN_01Strip.rhoLo supOwnBN_01Strip.rhoHi supOwnBN_01Strip.R
      supOwnBN_01Strip.bRhoHiHi supOwnBN_01Strip.bRhoLoHi supOwnBN_01Strip.sRhoLo = some ⟨false, 2387477962542643628⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_01Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01G0_head :
    checkSupportHGroupHeader ⟨221, 200⟩ supOwnBN_01G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01B0_bds :
    computeSubcellBounds ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ ⟨482903517, 500000000⟩ ⟨false, 2387477962542643628⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ supOwnBN_01B0 =
      some (⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩, ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩, ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩, ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_01B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 71770449139466⟩, ⟨false, 26938744586605051⟩), (⟨false, 76424929814539⟩, ⟨false, 26912313676793117⟩), (⟨false, 81063426119885⟩, ⟨false, 26885927356667672⟩), (⟨false, 85685988967090⟩, ⟨false, 26859585537696742⟩), (⟨false, 90292669107855⟩, ⟨false, 26833288131537691⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_01B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5188832526426177⟩, ⟨false, 72059407852419770⟩), (⟨false, 5323829738581346⟩, ⟨false, 70386431579469979⟩), (⟨false, 5443085314377895⟩, ⟨false, 68774972963129004⟩), (⟨false, 5547879388725735⟩, ⟨false, 67222281438694304⟩), (⟨false, 5639400577258197⟩, ⟨false, 65725651534275028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_01B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3874563992211863⟩, ⟨false, 10982522510126047⟩), (⟨false, 3717172588537508⟩, ⟨false, 9943255244193164⟩), (⟨false, 3553831334503757⟩, ⟨false, 9005827020509321⟩), (⟨false, 3387416154288331⟩, ⟨false, 8159909570344819⟩), (⟨false, 3220250993680952⟩, ⟨false, 7396256731993750⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_01B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2178520120840382⟩, ⟨false, 3058132266664764⟩), (⟨false, 1922412424014865⟩, ⟨false, 2557721250034137⟩), (⟨false, 1691150288291076⟩, ⟨false, 2140615359806696⟩), (⟨false, 1483744080844697⟩, ⟨false, 1792700628892650⟩), (⟨false, 1298780057651201⟩, ⟨false, 1502296770625019⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_01B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 747075651337970⟩, ⟨false, 593793585740231⟩), (⟨false, 590748184221156⟩, ⟨false, 448151723213917⟩), (⟨false, 465808391118794⟩, ⟨false, 338564320771333⟩), (⟨false, 366405611654234⟩, ⟨false, 256019958582642⟩), (⟨false, 287624254429372⟩, ⟨false, 193781721619229⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_01B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 63220415848033⟩, ⟨false, 40182714473848⟩, ⟨false, 25619215292657⟩, ⟨false, 16379711815554⟩, ⟨false, 10498995815816⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_01B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 36265232898⟩, ⟨false, 14371158709⟩, ⟨false, 5722545152⟩, ⟨false, 2288811355⟩, ⟨false, 919166479⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_01B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 59367902915⟩, ⟨false, 26443309533⟩, ⟨false, 12063474348⟩, ⟨false, 5640047405⟩, ⟨false, 2701569966⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c
      ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_01B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8535146755816329⟩, ⟨false, 8010662765403489⟩, ⟨false, 7550586257870353⟩, ⟨false, 7143249687090019⟩, ⟨false, 6779964061367912⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_01B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ ⟨482903517, 500000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ supOwnBN_01B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 71770449139466⟩, ⟨false, 26938744586605051⟩), (⟨false, 76424929814539⟩, ⟨false, 26912313676793117⟩), (⟨false, 81063426119885⟩, ⟨false, 26885927356667672⟩), (⟨false, 85685988967090⟩, ⟨false, 26859585537696742⟩), (⟨false, 90292669107855⟩, ⟨false, 26833288131537691⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5188832526426177⟩, ⟨false, 72059407852419770⟩), (⟨false, 5323829738581346⟩, ⟨false, 70386431579469979⟩), (⟨false, 5443085314377895⟩, ⟨false, 68774972963129004⟩), (⟨false, 5547879388725735⟩, ⟨false, 67222281438694304⟩), (⟨false, 5639400577258197⟩, ⟨false, 65725651534275028⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3874563992211863⟩, ⟨false, 10982522510126047⟩), (⟨false, 3717172588537508⟩, ⟨false, 9943255244193164⟩), (⟨false, 3553831334503757⟩, ⟨false, 9005827020509321⟩), (⟨false, 3387416154288331⟩, ⟨false, 8159909570344819⟩), (⟨false, 3220250993680952⟩, ⟨false, 7396256731993750⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2178520120840382⟩, ⟨false, 3058132266664764⟩), (⟨false, 1922412424014865⟩, ⟨false, 2557721250034137⟩), (⟨false, 1691150288291076⟩, ⟨false, 2140615359806696⟩), (⟨false, 1483744080844697⟩, ⟨false, 1792700628892650⟩), (⟨false, 1298780057651201⟩, ⟨false, 1502296770625019⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 747075651337970⟩, ⟨false, 593793585740231⟩), (⟨false, 590748184221156⟩, ⟨false, 448151723213917⟩), (⟨false, 465808391118794⟩, ⟨false, 338564320771333⟩), (⟨false, 366405611654234⟩, ⟨false, 256019958582642⟩), (⟨false, 287624254429372⟩, ⟨false, 193781721619229⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 63220415848033⟩, ⟨false, 40182714473848⟩, ⟨false, 25619215292657⟩, ⟨false, 16379711815554⟩, ⟨false, 10498995815816⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 36265232898⟩, ⟨false, 14371158709⟩, ⟨false, 5722545152⟩, ⟨false, 2288811355⟩, ⟨false, 919166479⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 59367902915⟩, ⟨false, 26443309533⟩, ⟨false, 12063474348⟩, ⟨false, 5640047405⟩, ⟨false, 2701569966⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8535146755816329⟩, ⟨false, 8010662765403489⟩, ⟨false, 7550586257870353⟩, ⟨false, 7143249687090019⟩, ⟨false, 6779964061367912⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_01B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ ⟨482903517, 500000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2387477962542643628⟩ ⟨90497, 100000⟩ ⟨1, 1⟩ supOwnBN_01B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_01B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_01B0.lowPanels) (congrArg₂ List.append supOwnBN_01B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 103163709479354725⟩, ⟨false, 103163709479354725⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_01B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_01B0.highPanels) (congrArg₂ List.append supOwnBN_01B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ supOwnBN_01B0.c ⟨⟨false, 2387477962542643628⟩, ⟨false, 2387477962542643628⟩⟩ ⟨⟨false, 1706323826818133529⟩, ⟨false, 1706323826818133529⟩⟩ ⟨⟨false, 9231114964040804⟩, ⟨false, 9231114964040804⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_01B0.highPanels)) = [])))))))))
    supOwnBN_01B0_fin

private theorem supOwnBN_01G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨441, 400⟩ ⟨221, 200⟩ ⟨3, 1⟩ ⟨482903517, 500000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2387477962542643628⟩ supOwnBN_01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_01G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_01B0] at hsc
  cases hsc with
  | head => exact supOwnBN_01B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_01Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_01Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_01_head supOwnBN_01_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_01G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_02_dbase :
    computeStripDBaseHi supOwnBN_02Strip.rhoLo supOwnBN_02Strip.rhoHi supOwnBN_02Strip.R
      supOwnBN_02Strip.bRhoHiHi supOwnBN_02Strip.bRhoLoHi supOwnBN_02Strip.sRhoLo = some ⟨false, 2391411171549432456⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_02Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02G0_head :
    checkSupportHGroupHeader ⟨111, 100⟩ supOwnBN_02G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02B0_bds :
    computeSubcellBounds ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ ⟨964218549, 1000000000⟩ ⟨false, 2391411171549432456⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ supOwnBN_02B0 =
      some (⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩, ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩, ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩, ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_02B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70683573580832⟩, ⟨false, 26949121391011822⟩), (⟨false, 75270900765841⟩, ⟨false, 26923363835177549⟩), (⟨false, 79842887462110⟩, ⟨false, 26897648603291182⟩), (⟨false, 84399581253440⟩, ⟨false, 26871975613508659⟩), (⟨false, 88941029578096⟩, ⟨false, 26846344784156374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_02B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5171831508404110⟩, ⟨false, 72732884269962959⟩), (⟨false, 5311149369860631⟩, ⟨false, 71078556870139383⟩), (⟨false, 5434883368411997⟩, ⟨false, 69483736108912416⟩), (⟨false, 5544274398337408⟩, ⟨false, 67945769992343404⟩), (⟨false, 5640450964175806⟩, ⟨false, 66462204859414478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_02B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3949663821181257⟩, ⟨false, 11420327135690056⟩), (⟨false, 3799348724308283⟩, ⟨false, 10364938151075401⟩), (⟨false, 3642018940568017⟩, ⟨false, 9410558830931206⟩), (⟨false, 3480589893169269⟩, ⟨false, 8547183034717913⟩), (⟨false, 3317439595668643⟩, ⟨false, 7765828621389966⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_02B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2287935295469241⟩, ⟨false, 3280705801199039⟩), (⟨false, 2028742650496105⟩, ⟨false, 2755991407593225⟩), (⟨false, 1793255596785616⟩, ⟨false, 2316668452122409⟩), (⟨false, 1580812690614602⟩, ⟨false, 1948592393372800⟩), (⟨false, 1390275155888940⟩, ⟨false, 1640003413093359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_02B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 813775201215478⟩, ⟨false, 663250700470177⟩), (⟨false, 648220138788520⟩, ⟨false, 504070343491017⟩), (⟨false, 514847591850049⟩, ⟨false, 383453802690572⟩), (⟨false, 407906056485364⟩, ⟨false, 291967305468432⟩), (⟨false, 322554944678127⟩, ⟨false, 222507845389135⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_02B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 78620199517233⟩, ⟨false, 50600377216650⟩, ⟨false, 32666503648096⟩, ⟨false, 21147202766215⟩, ⟨false, 13724413431062⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_02B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 57855453124⟩, ⟨false, 23671776875⟩, ⟨false, 9730350953⟩, ⟨false, 4016625100⟩, ⟨false, 1664443129⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_02B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 45046277905⟩, ⟨false, 19363060588⟩, ⟨false, 8517672200⟩, ⟨false, 3839386401⟩, ⟨false, 1774047265⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c
      ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_02B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7315932525363287⟩, ⟨false, 6830960806087933⟩, ⟨false, 6405646900893867⟩, ⟨false, 6029632149307258⟩, ⟨false, 5694806609503402⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_02B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ ⟨964218549, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ supOwnBN_02B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70683573580832⟩, ⟨false, 26949121391011822⟩), (⟨false, 75270900765841⟩, ⟨false, 26923363835177549⟩), (⟨false, 79842887462110⟩, ⟨false, 26897648603291182⟩), (⟨false, 84399581253440⟩, ⟨false, 26871975613508659⟩), (⟨false, 88941029578096⟩, ⟨false, 26846344784156374⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5171831508404110⟩, ⟨false, 72732884269962959⟩), (⟨false, 5311149369860631⟩, ⟨false, 71078556870139383⟩), (⟨false, 5434883368411997⟩, ⟨false, 69483736108912416⟩), (⟨false, 5544274398337408⟩, ⟨false, 67945769992343404⟩), (⟨false, 5640450964175806⟩, ⟨false, 66462204859414478⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3949663821181257⟩, ⟨false, 11420327135690056⟩), (⟨false, 3799348724308283⟩, ⟨false, 10364938151075401⟩), (⟨false, 3642018940568017⟩, ⟨false, 9410558830931206⟩), (⟨false, 3480589893169269⟩, ⟨false, 8547183034717913⟩), (⟨false, 3317439595668643⟩, ⟨false, 7765828621389966⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2287935295469241⟩, ⟨false, 3280705801199039⟩), (⟨false, 2028742650496105⟩, ⟨false, 2755991407593225⟩), (⟨false, 1793255596785616⟩, ⟨false, 2316668452122409⟩), (⟨false, 1580812690614602⟩, ⟨false, 1948592393372800⟩), (⟨false, 1390275155888940⟩, ⟨false, 1640003413093359⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 813775201215478⟩, ⟨false, 663250700470177⟩), (⟨false, 648220138788520⟩, ⟨false, 504070343491017⟩), (⟨false, 514847591850049⟩, ⟨false, 383453802690572⟩), (⟨false, 407906056485364⟩, ⟨false, 291967305468432⟩), (⟨false, 322554944678127⟩, ⟨false, 222507845389135⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 78620199517233⟩, ⟨false, 50600377216650⟩, ⟨false, 32666503648096⟩, ⟨false, 21147202766215⟩, ⟨false, 13724413431062⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 57855453124⟩, ⟨false, 23671776875⟩, ⟨false, 9730350953⟩, ⟨false, 4016625100⟩, ⟨false, 1664443129⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 45046277905⟩, ⟨false, 19363060588⟩, ⟨false, 8517672200⟩, ⟨false, 3839386401⟩, ⟨false, 1774047265⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7315932525363287⟩, ⟨false, 6830960806087933⟩, ⟨false, 6405646900893867⟩, ⟨false, 6029632149307258⟩, ⟨false, 5694806609503402⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_02B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ ⟨964218549, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2391411171549432456⟩ ⟨9009, 10000⟩ ⟨1, 1⟩ supOwnBN_02B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_02B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_02B0.lowPanels) (congrArg₂ List.append supOwnBN_02B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 105663959449113295⟩, ⟨false, 105663959449113295⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_02B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_02B0.highPanels) (congrArg₂ List.append supOwnBN_02B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ supOwnBN_02B0.c ⟨⟨false, 2391411171549432456⟩, ⟨false, 2391411171549432456⟩⟩ ⟨⟨false, 1732676318352004317⟩, ⟨false, 1732676318352004317⟩⟩ ⟨⟨false, 9683983065500323⟩, ⟨false, 9683983065500323⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_02B0.highPanels)) = [])))))))))
    supOwnBN_02B0_fin

private theorem supOwnBN_02G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨221, 200⟩ ⟨111, 100⟩ ⟨3, 1⟩ ⟨964218549, 1000000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2391411171549432456⟩ supOwnBN_02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_02G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_02B0] at hsc
  cases hsc with
  | head => exact supOwnBN_02B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_02Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_02Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_02_head supOwnBN_02_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_02G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_02G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_03_dbase :
    computeStripDBaseHi supOwnBN_03Strip.rhoLo supOwnBN_03Strip.rhoHi supOwnBN_03Strip.R
      supOwnBN_03Strip.bRhoHiHi supOwnBN_03Strip.bRhoLoHi supOwnBN_03Strip.sRhoLo = some ⟨false, 2395348489568463702⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_03Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03G0_head :
    checkSupportHGroupHeader ⟨223, 200⟩ supOwnBN_03G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03B0_bds :
    computeSubcellBounds ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ ⟨240658407, 250000000⟩ ⟨false, 2395348489568463702⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ supOwnBN_03B0 =
      some (⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩, ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩, ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩, ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_03B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 75203881438385⟩, ⟨false, 26938744586605051⟩), (⟨false, 80081031197657⟩, ⟨false, 26912313676793117⟩), (⟨false, 84941432279745⟩, ⟨false, 26885927356667672⟩), (⟨false, 89785138030778⟩, ⟨false, 26859585537696742⟩), (⟨false, 94612201629331⟩, ⟨false, 26833288131537691⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_03B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5423574876933520⟩, ⟨false, 72059407852419770⟩), (⟨false, 5564819019910603⟩, ⟨false, 70386431579469979⟩), (⟨false, 5689615761916559⟩, ⟨false, 68774972963129004⟩), (⟨false, 5799300349304450⟩, ⟨false, 67222281438694304⟩), (⟨false, 5895115631660365⟩, ⟨false, 65725651534275028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_03B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4034863645168301⟩, ⟨false, 10982522510126047⟩), (⟨false, 3871066429219642⟩, ⟨false, 9943255244193164⟩), (⟨false, 3701060448415199⟩, ⟨false, 9005827020509321⟩), (⟨false, 3527840911079268⟩, ⟨false, 8159909570344819⟩), (⟨false, 3353828458948686⟩, ⟨false, 7396256731993750⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_03B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2260437367347933⟩, ⟨false, 3058132266664764⟩), (⟨false, 1994730116428647⟩, ⟨false, 2557721250034137⟩), (⟨false, 1754787395190655⟩, ⟨false, 2140615359806696⟩), (⟨false, 1539586705751521⟩, ⟨false, 1792700628892650⟩), (⟨false, 1347664613691967⟩, ⟨false, 1502296770625019⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_03B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 775550550257931⟩, ⟨false, 593793585740231⟩), (⟨false, 613348942676502⟩, ⟨false, 448151723213917⟩), (⟨false, 483682704689617⟩, ⟨false, 338564320771333⟩), (⟨false, 380563300858030⟩, ⟨false, 256019958582642⟩), (⟨false, 298924544695909⟩, ⟨false, 193781721619229⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_03B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 65686000092820⟩, ⟨false, 41824659901234⟩, ⟨false, 26713895026879⟩, ⟨false, 17110272336743⟩, ⟨false, 10986995099331⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_03B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 47559865829⟩, ⟨false, 19041285746⟩, ⟨false, 7659049522⟩, ⟨false, 3094148652⟩, ⟨false, 1255060072⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_03B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 81869203766⟩, ⟨false, 36837007851⟩, ⟨false, 16936942912⟩, ⟨false, 7964796663⟩, ⟨false, 3831786296⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c
      ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_03B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9045861384380124⟩, ⟨false, 8494058440355289⟩, ⟨false, 8009735743961062⟩, ⟨false, 7581613486416274⟩, ⟨false, 7200062093052357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_03B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ ⟨240658407, 250000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ supOwnBN_03B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 75203881438385⟩, ⟨false, 26938744586605051⟩), (⟨false, 80081031197657⟩, ⟨false, 26912313676793117⟩), (⟨false, 84941432279745⟩, ⟨false, 26885927356667672⟩), (⟨false, 89785138030778⟩, ⟨false, 26859585537696742⟩), (⟨false, 94612201629331⟩, ⟨false, 26833288131537691⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5423574876933520⟩, ⟨false, 72059407852419770⟩), (⟨false, 5564819019910603⟩, ⟨false, 70386431579469979⟩), (⟨false, 5689615761916559⟩, ⟨false, 68774972963129004⟩), (⟨false, 5799300349304450⟩, ⟨false, 67222281438694304⟩), (⟨false, 5895115631660365⟩, ⟨false, 65725651534275028⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4034863645168301⟩, ⟨false, 10982522510126047⟩), (⟨false, 3871066429219642⟩, ⟨false, 9943255244193164⟩), (⟨false, 3701060448415199⟩, ⟨false, 9005827020509321⟩), (⟨false, 3527840911079268⟩, ⟨false, 8159909570344819⟩), (⟨false, 3353828458948686⟩, ⟨false, 7396256731993750⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2260437367347933⟩, ⟨false, 3058132266664764⟩), (⟨false, 1994730116428647⟩, ⟨false, 2557721250034137⟩), (⟨false, 1754787395190655⟩, ⟨false, 2140615359806696⟩), (⟨false, 1539586705751521⟩, ⟨false, 1792700628892650⟩), (⟨false, 1347664613691967⟩, ⟨false, 1502296770625019⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 775550550257931⟩, ⟨false, 593793585740231⟩), (⟨false, 613348942676502⟩, ⟨false, 448151723213917⟩), (⟨false, 483682704689617⟩, ⟨false, 338564320771333⟩), (⟨false, 380563300858030⟩, ⟨false, 256019958582642⟩), (⟨false, 298924544695909⟩, ⟨false, 193781721619229⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 65686000092820⟩, ⟨false, 41824659901234⟩, ⟨false, 26713895026879⟩, ⟨false, 17110272336743⟩, ⟨false, 10986995099331⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 47559865829⟩, ⟨false, 19041285746⟩, ⟨false, 7659049522⟩, ⟨false, 3094148652⟩, ⟨false, 1255060072⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 81869203766⟩, ⟨false, 36837007851⟩, ⟨false, 16936942912⟩, ⟨false, 7964796663⟩, ⟨false, 3831786296⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9045861384380124⟩, ⟨false, 8494058440355289⟩, ⟨false, 8009735743961062⟩, ⟨false, 7581613486416274⟩, ⟨false, 7200062093052357⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_03B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ ⟨240658407, 250000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2395348489568463702⟩ ⟨44843, 50000⟩ ⟨1, 1⟩ supOwnBN_03B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_03B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_03B0.lowPanels) (congrArg₂ List.append supOwnBN_03B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 108112904699587382⟩, ⟨false, 108112904699587382⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_03B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_03B0.highPanels) (congrArg₂ List.append supOwnBN_03B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ supOwnBN_03B0.c ⟨⟨false, 2395348489568463702⟩, ⟨false, 2395348489568463702⟩⟩ ⟨⟨false, 1759028809885875106⟩, ⟨false, 1759028809885875106⟩⟩ ⟨⟨false, 10138071079321117⟩, ⟨false, 10138071079321117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_03B0.highPanels)) = [])))))))))
    supOwnBN_03B0_fin

private theorem supOwnBN_03G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨111, 100⟩ ⟨223, 200⟩ ⟨3, 1⟩ ⟨240658407, 250000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2395348489568463702⟩ supOwnBN_03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_03G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_03B0] at hsc
  cases hsc with
  | head => exact supOwnBN_03B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_03Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_03Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_03_head supOwnBN_03_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_03G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_04_dbase :
    computeStripDBaseHi supOwnBN_04Strip.rhoLo supOwnBN_04Strip.rhoHi supOwnBN_04Strip.R
      supOwnBN_04Strip.bRhoHiHi supOwnBN_04Strip.bRhoLoHi supOwnBN_04Strip.sRhoLo = some ⟨false, 2399289911988051349⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_04Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04G0_head :
    checkSupportHGroupHeader ⟨28, 25⟩ supOwnBN_04G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04B0_bds :
    computeSubcellBounds ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ ⟨961052267, 1000000000⟩ ⟨false, 2399289911988051349⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ supOwnBN_04B0 =
      some (⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩, ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩, ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩, ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_04B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 76869492720451⟩, ⟨false, 26938744586605051⟩), (⟨false, 81854662821966⟩, ⟨false, 26912313676793117⟩), (⟨false, 86822713482660⟩, ⟨false, 26885927356667672⟩), (⟨false, 91773699229592⟩, ⟨false, 26859585537696742⟩), (⟨false, 96707674418561⟩, ⟨false, 26833288131537691⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_04B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5537354509683895⟩, ⟨false, 72059407852419770⟩), (⟨false, 5681630085607591⟩, ⟨false, 70386431579469979⟩), (⟨false, 5809116441467070⟩, ⟨false, 68774972963129004⟩), (⟨false, 5921175284621098⟩, ⟨false, 67222281438694304⟩), (⟨false, 6019075745549980⟩, ⟨false, 65725651534275028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_04B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4112535090359262⟩, ⟨false, 10982522510126047⟩), (⟨false, 3945645205106794⟩, ⟨false, 9943255244193164⟩), (⟨false, 3772419798104184⟩, ⟨false, 9005827020509321⟩), (⟨false, 3595911904152458⟩, ⟨false, 8159909570344819⟩), (⟨false, 3418589058614844⟩, ⟨false, 7396256731993750⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_04B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2300218038619720⟩, ⟨false, 3058132266664764⟩), (⟨false, 2029862653581455⟩, ⟨false, 2557721250034137⟩), (⟨false, 1785714191755790⟩, ⟨false, 2140615359806696⟩), (⟨false, 1566734945021579⟩, ⟨false, 1792700628892650⟩), (⟨false, 1371437999062292⟩, ⟨false, 1502296770625019⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_04B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 789435923919731⟩, ⟨false, 593793585740231⟩), (⟨false, 624381259272448⟩, ⟨false, 448151723213917⟩), (⟨false, 492461284683918⟩, ⟨false, 338564320771333⟩), (⟨false, 387622715038047⟩, ⟨false, 256019958582642⟩), (⟨false, 304601473335271⟩, ⟨false, 193781721619229⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_04B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 66956342159268⟩, ⟨false, 42671651728192⟩, ⟨false, 27279260732661⟩, ⟨false, 17488039600985⟩, ⟨false, 11239644176345⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_04B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 54556863481⟩, ⟨false, 21957361537⟩, ⟨false, 8877044761⟩, ⟨false, 3604123727⟩, ⟨false, 1469132209⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_04B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 95840882558⟩, ⟨false, 43375977190⟩, ⟨false, 20038071830⟩, ⟨false, 9458243402⟩, ⟨false, 4563423399⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c
      ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_04B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9323569352753194⟩, ⟨false, 8756611946754049⟩, ⟨false, 8258751499613580⟩, ⟨false, 7818913150555603⟩, ⟨false, 7427001966852256⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_04B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ ⟨961052267, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ supOwnBN_04B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 76869492720451⟩, ⟨false, 26938744586605051⟩), (⟨false, 81854662821966⟩, ⟨false, 26912313676793117⟩), (⟨false, 86822713482660⟩, ⟨false, 26885927356667672⟩), (⟨false, 91773699229592⟩, ⟨false, 26859585537696742⟩), (⟨false, 96707674418561⟩, ⟨false, 26833288131537691⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5537354509683895⟩, ⟨false, 72059407852419770⟩), (⟨false, 5681630085607591⟩, ⟨false, 70386431579469979⟩), (⟨false, 5809116441467070⟩, ⟨false, 68774972963129004⟩), (⟨false, 5921175284621098⟩, ⟨false, 67222281438694304⟩), (⟨false, 6019075745549980⟩, ⟨false, 65725651534275028⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4112535090359262⟩, ⟨false, 10982522510126047⟩), (⟨false, 3945645205106794⟩, ⟨false, 9943255244193164⟩), (⟨false, 3772419798104184⟩, ⟨false, 9005827020509321⟩), (⟨false, 3595911904152458⟩, ⟨false, 8159909570344819⟩), (⟨false, 3418589058614844⟩, ⟨false, 7396256731993750⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2300218038619720⟩, ⟨false, 3058132266664764⟩), (⟨false, 2029862653581455⟩, ⟨false, 2557721250034137⟩), (⟨false, 1785714191755790⟩, ⟨false, 2140615359806696⟩), (⟨false, 1566734945021579⟩, ⟨false, 1792700628892650⟩), (⟨false, 1371437999062292⟩, ⟨false, 1502296770625019⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 789435923919731⟩, ⟨false, 593793585740231⟩), (⟨false, 624381259272448⟩, ⟨false, 448151723213917⟩), (⟨false, 492461284683918⟩, ⟨false, 338564320771333⟩), (⟨false, 387622715038047⟩, ⟨false, 256019958582642⟩), (⟨false, 304601473335271⟩, ⟨false, 193781721619229⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 66956342159268⟩, ⟨false, 42671651728192⟩, ⟨false, 27279260732661⟩, ⟨false, 17488039600985⟩, ⟨false, 11239644176345⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 54556863481⟩, ⟨false, 21957361537⟩, ⟨false, 8877044761⟩, ⟨false, 3604123727⟩, ⟨false, 1469132209⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 95840882558⟩, ⟨false, 43375977190⟩, ⟨false, 20038071830⟩, ⟨false, 9458243402⟩, ⟨false, 4563423399⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9323569352753194⟩, ⟨false, 8756611946754049⟩, ⟨false, 8258751499613580⟩, ⟨false, 7818913150555603⟩, ⟨false, 7427001966852256⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_04B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ ⟨961052267, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2399289911988051349⟩ ⟨17857, 20000⟩ ⟨1, 1⟩ supOwnBN_04B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_04B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_04B0.lowPanels) (congrArg₂ List.append supOwnBN_04B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 110513962905902845⟩, ⟨false, 110513962905902845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_04B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_04B0.highPanels) (congrArg₂ List.append supOwnBN_04B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ supOwnBN_04B0.c ⟨⟨false, 2399289911988051349⟩, ⟨false, 2399289911988051349⟩⟩ ⟨⟨false, 1785381301419745894⟩, ⟨false, 1785381301419745894⟩⟩ ⟨⟨false, 10593380337139335⟩, ⟨false, 10593380337139335⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_04B0.highPanels)) = [])))))))))
    supOwnBN_04B0_fin

private theorem supOwnBN_04G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨223, 200⟩ ⟨28, 25⟩ ⟨3, 1⟩ ⟨961052267, 1000000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2399289911988051349⟩ supOwnBN_04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_04G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_04B0] at hsc
  cases hsc with
  | head => exact supOwnBN_04B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_04Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_04Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_04_head supOwnBN_04_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_04G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_05_dbase :
    computeStripDBaseHi supOwnBN_05Strip.rhoLo supOwnBN_05Strip.rhoHi supOwnBN_05Strip.R
      supOwnBN_05Strip.bRhoHiHi supOwnBN_05Strip.bRhoLoHi supOwnBN_05Strip.sRhoLo = some ⟨false, 2403235428431901854⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_05Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05G0_head :
    checkSupportHGroupHeader ⟨9, 8⟩ supOwnBN_05G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05B0_bds :
    computeSubcellBounds ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ ⟨959474457, 1000000000⟩ ⟨false, 2403235428431901854⟩ ⟨11111, 12500⟩ ⟨1, 1⟩ supOwnBN_05B0 =
      some (⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩, ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩, ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩, ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_05B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 75490981121430⟩, ⟨false, 26949121391011822⟩), (⟨false, 80390310779659⟩, ⟨false, 26923363835177549⟩), (⟨false, 85273257114115⟩, ⟨false, 26897648603291182⟩), (⟨false, 90139870943353⟩, ⟨false, 26871975613508659⟩), (⟨false, 94990202930516⟩, ⟨false, 26846344784156374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_05B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5504972453051127⟩, ⟨false, 72732884269962959⟩), (⟨false, 5653459916310060⟩, ⟨false, 71078556870139383⟩), (⟨false, 5785368344947456⟩, ⟨false, 69483736108912416⟩), (⟨false, 5902016145117354⟩, ⟨false, 67945769992343404⟩), (⟨false, 6004602877224408⟩, ⟨false, 66462204859414478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_05B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4183118015015403⟩, ⟨false, 11420327135690056⟩), (⟨false, 4024097055297029⟩, ⟨false, 10364938151075401⟩), (⟨false, 3857626512727373⟩, ⟨false, 9410558830931206⟩), (⟨false, 3686794368726754⟩, ⟨false, 8547183034717913⟩), (⟨false, 3514119908013842⟩, ⟨false, 7765828621389966⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_05B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2411563002186675⟩, ⟨false, 3280705801199039⟩), (⟨false, 2138457155672272⟩, ⟨false, 2755991407593225⟩), (⟨false, 1890303700571291⟩, ⟨false, 2316668452122409⟩), (⟨false, 1666413574777454⟩, ⟨false, 1948592393372800⟩), (⟨false, 1465593217497791⟩, ⟨false, 1640003413093359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_05B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 857700671205908⟩, ⟨false, 663250700470177⟩), (⟨false, 683360751532707⟩, ⟨false, 504070343491017⟩), (⟨false, 543044439647544⟩, ⟨false, 383453802690572⟩), (⟨false, 430642731124949⟩, ⟨false, 291967305468432⟩), (⟨false, 340920665748150⟩, ⟨false, 222507845389135⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_05B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 83010315144573⟩, ⟨false, 53561516734455⟩, ⟨false, 34665915722026⟩, ⟨false, 22498550525057⟩, ⟨false, 14638554120375⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_05B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 83137374951⟩, ⟨false, 34500733622⟩, ⟨false, 14381253112⟩, ⟨false, 6019629354⟩, ⟨false, 2529418538⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_05B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 73623135982⟩, ⟨false, 32200350411⟩, ⟨false, 14359930962⟩, ⟨false, 6539792679⟩, ⟨false, 3044581450⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c
      ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_05B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7999404730893482⟩, ⟨false, 7476865462685193⟩, ⟨false, 7019477177009453⟩, ⟨false, 6615484615027086⟩, ⟨false, 6256093188168662⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_05B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ ⟨959474457, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨11111, 12500⟩ ⟨1, 1⟩ supOwnBN_05B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 75490981121430⟩, ⟨false, 26949121391011822⟩), (⟨false, 80390310779659⟩, ⟨false, 26923363835177549⟩), (⟨false, 85273257114115⟩, ⟨false, 26897648603291182⟩), (⟨false, 90139870943353⟩, ⟨false, 26871975613508659⟩), (⟨false, 94990202930516⟩, ⟨false, 26846344784156374⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5504972453051127⟩, ⟨false, 72732884269962959⟩), (⟨false, 5653459916310060⟩, ⟨false, 71078556870139383⟩), (⟨false, 5785368344947456⟩, ⟨false, 69483736108912416⟩), (⟨false, 5902016145117354⟩, ⟨false, 67945769992343404⟩), (⟨false, 6004602877224408⟩, ⟨false, 66462204859414478⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4183118015015403⟩, ⟨false, 11420327135690056⟩), (⟨false, 4024097055297029⟩, ⟨false, 10364938151075401⟩), (⟨false, 3857626512727373⟩, ⟨false, 9410558830931206⟩), (⟨false, 3686794368726754⟩, ⟨false, 8547183034717913⟩), (⟨false, 3514119908013842⟩, ⟨false, 7765828621389966⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2411563002186675⟩, ⟨false, 3280705801199039⟩), (⟨false, 2138457155672272⟩, ⟨false, 2755991407593225⟩), (⟨false, 1890303700571291⟩, ⟨false, 2316668452122409⟩), (⟨false, 1666413574777454⟩, ⟨false, 1948592393372800⟩), (⟨false, 1465593217497791⟩, ⟨false, 1640003413093359⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 857700671205908⟩, ⟨false, 663250700470177⟩), (⟨false, 683360751532707⟩, ⟨false, 504070343491017⟩), (⟨false, 543044439647544⟩, ⟨false, 383453802690572⟩), (⟨false, 430642731124949⟩, ⟨false, 291967305468432⟩), (⟨false, 340920665748150⟩, ⟨false, 222507845389135⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 83010315144573⟩, ⟨false, 53561516734455⟩, ⟨false, 34665915722026⟩, ⟨false, 22498550525057⟩, ⟨false, 14638554120375⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 83137374951⟩, ⟨false, 34500733622⟩, ⟨false, 14381253112⟩, ⟨false, 6019629354⟩, ⟨false, 2529418538⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 73623135982⟩, ⟨false, 32200350411⟩, ⟨false, 14359930962⟩, ⟨false, 6539792679⟩, ⟨false, 3044581450⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7999404730893482⟩, ⟨false, 7476865462685193⟩, ⟨false, 7019477177009453⟩, ⟨false, 6615484615027086⟩, ⟨false, 6256093188168662⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_05B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ ⟨959474457, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2403235428431901854⟩ ⟨11111, 12500⟩ ⟨1, 1⟩ supOwnBN_05B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_05B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_05B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_05B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_05B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_05B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_05B0.lowPanels) (congrArg₂ List.append supOwnBN_05B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 112870198525031222⟩, ⟨false, 112870198525031222⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_05B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_05B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_05B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_05B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_05B0.highPanels) (congrArg₂ List.append supOwnBN_05B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ supOwnBN_05B0.c ⟨⟨false, 2403235428431901854⟩, ⟨false, 2403235428431901854⟩⟩ ⟨⟨false, 1811733792953616678⟩, ⟨false, 1811733792953616678⟩⟩ ⟨⟨false, 11049912473810840⟩, ⟨false, 11049912473810840⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_05B0.highPanels)) = [])))))))))
    supOwnBN_05B0_fin

private theorem supOwnBN_05G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨28, 25⟩ ⟨9, 8⟩ ⟨3, 1⟩ ⟨959474457, 1000000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2403235428431901854⟩ supOwnBN_05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_05G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_05B0] at hsc
  cases hsc with
  | head => exact supOwnBN_05B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_05Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_05Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_05_head supOwnBN_05_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_05G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_05G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
