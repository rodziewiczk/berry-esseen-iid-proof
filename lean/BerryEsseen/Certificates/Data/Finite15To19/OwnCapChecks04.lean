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

private theorem supOwnB0_32_dbase :
    computeStripDBaseHi supOwnB0_32Strip.rhoLo supOwnB0_32Strip.rhoHi supOwnB0_32Strip.R
      supOwnB0_32Strip.bRhoHiHi supOwnB0_32Strip.bRhoLoHi supOwnB0_32Strip.sRhoLo = some ⟨false, 2350318878174051255⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_32Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_32G0_head :
    checkSupportHGroupHeader ⟨423, 400⟩ supOwnB0_32G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_32B0_bds :
    computeSubcellBounds ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ ⟨490538333, 500000000⟩ ⟨false, 2350318878174051255⟩ ⟨47281, 50000⟩ ⟨1, 1⟩ supOwnB0_32B0 =
      some (⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩, ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩, ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩, ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_32B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 55975761138789⟩, ⟨false, 26922934901385721⟩), (⟨false, 59601874771179⟩, ⟨false, 26895479030130051⟩), (⟨false, 63215034653520⟩, ⟨false, 26868071313314288⟩), (⟨false, 66815283687116⟩, ⟨false, 26840711651531366⟩), (⟨false, 70402664633174⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_32B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4066897486771457⟩, ⟨false, 71051494892337873⟩), (⟨false, 4166075063807574⟩, ⟨false, 69351699169401412⟩), (⟨false, 4252772150786415⟩, ⟨false, 67716493202414355⟩), (⟨false, 4328042167020720⟩, ⟨false, 66142864298708651⟩), (⟨false, 4392881566407746⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_32B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3332923371165209⟩, ⟨false, 10970213446367635⟩), (⟨false, 3169877082824649⟩, ⟨false, 9866675145805611⟩), (⟨false, 3004972161926832⟩, ⟨false, 8878905893198772⟩), (⟨false, 2840610238523754⟩, ⟨false, 7994246461656374⟩), (⟨false, 2678653191492044⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_32B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1585213714947745⟩, ⟨false, 2354656356083646⟩), (⟨false, 1363911455142606⟩, ⟨false, 1926163293723454⟩), (⟨false, 1170344877063407⟩, ⟨false, 1577128279802553⟩), (⟨false, 1001972299496723⟩, ⟨false, 1292527219318846⟩), (⟨false, 856179004737881⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_32B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 389642629367580⟩, ⟨false, 314472891415776⟩), (⟨false, 293623475582623⟩, ⟨false, 226880612878071⟩), (⟨false, 220830077740484⟩, ⟨false, 163912709000205⟩), (⟨false, 165818709155619⟩, ⟨false, 118579255003646⟩), (⟨false, 124351159373304⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_32B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10801413814646⟩, ⟨false, 6204193662053⟩, ⟨false, 3575094075395⟩, ⟨false, 2066081782405⟩, ⟨false, 1197144543683⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_32B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 1376279396⟩, ⟨false, 451339266⟩, ⟨false, 148794570⟩, ⟨false, 49285245⟩, ⟨false, 16394053⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_32B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 23616583017⟩, ⟨false, 10567834085⟩, ⟨false, 4860038419⟩, ⟨false, 2292715302⟩, ⟨false, 1106447924⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c
      ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_32B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8562256179482533⟩, ⟨false, 8069085955539691⟩, ⟨false, 7633858361729350⟩, ⟨false, 7246191710241192⟩, ⟨false, 6898588340946548⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_32B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ ⟨490538333, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨47281, 50000⟩ ⟨1, 1⟩ supOwnB0_32B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 55975761138789⟩, ⟨false, 26922934901385721⟩), (⟨false, 59601874771179⟩, ⟨false, 26895479030130051⟩), (⟨false, 63215034653520⟩, ⟨false, 26868071313314288⟩), (⟨false, 66815283687116⟩, ⟨false, 26840711651531366⟩), (⟨false, 70402664633174⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4066897486771457⟩, ⟨false, 71051494892337873⟩), (⟨false, 4166075063807574⟩, ⟨false, 69351699169401412⟩), (⟨false, 4252772150786415⟩, ⟨false, 67716493202414355⟩), (⟨false, 4328042167020720⟩, ⟨false, 66142864298708651⟩), (⟨false, 4392881566407746⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3332923371165209⟩, ⟨false, 10970213446367635⟩), (⟨false, 3169877082824649⟩, ⟨false, 9866675145805611⟩), (⟨false, 3004972161926832⟩, ⟨false, 8878905893198772⟩), (⟨false, 2840610238523754⟩, ⟨false, 7994246461656374⟩), (⟨false, 2678653191492044⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1585213714947745⟩, ⟨false, 2354656356083646⟩), (⟨false, 1363911455142606⟩, ⟨false, 1926163293723454⟩), (⟨false, 1170344877063407⟩, ⟨false, 1577128279802553⟩), (⟨false, 1001972299496723⟩, ⟨false, 1292527219318846⟩), (⟨false, 856179004737881⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 389642629367580⟩, ⟨false, 314472891415776⟩), (⟨false, 293623475582623⟩, ⟨false, 226880612878071⟩), (⟨false, 220830077740484⟩, ⟨false, 163912709000205⟩), (⟨false, 165818709155619⟩, ⟨false, 118579255003646⟩), (⟨false, 124351159373304⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10801413814646⟩, ⟨false, 6204193662053⟩, ⟨false, 3575094075395⟩, ⟨false, 2066081782405⟩, ⟨false, 1197144543683⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 1376279396⟩, ⟨false, 451339266⟩, ⟨false, 148794570⟩, ⟨false, 49285245⟩, ⟨false, 16394053⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 23616583017⟩, ⟨false, 10567834085⟩, ⟨false, 4860038419⟩, ⟨false, 2292715302⟩, ⟨false, 1106447924⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8562256179482533⟩, ⟨false, 8069085955539691⟩, ⟨false, 7633858361729350⟩, ⟨false, 7246191710241192⟩, ⟨false, 6898588340946548⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_32B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ ⟨490538333, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2350318878174051255⟩ ⟨47281, 50000⟩ ⟨1, 1⟩ supOwnB0_32B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_32B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_32B0.lowPanels) (congrArg₂ List.append supOwnB0_32B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_32B0.lowPanels) (congrArg₂ List.append supOwnB0_32B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_32B0.lowPanels) (congrArg₂ List.append supOwnB0_32B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_32B0.lowPanels) (congrArg₂ List.append supOwnB0_32B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_32B0.lowPanels) (congrArg₂ List.append supOwnB0_32B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 75844659146986274⟩, ⟨false, 75844659146986274⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_32B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_32B0.highPanels) (congrArg₂ List.append supOwnB0_32B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_32B0.highPanels) (congrArg₂ List.append supOwnB0_32B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_32B0.highPanels) (congrArg₂ List.append supOwnB0_32B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_32B0.highPanels) (congrArg₂ List.append supOwnB0_32B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ supOwnB0_32B0.c ⟨⟨false, 2350318878174051255⟩, ⟨false, 2350318878174051255⟩⟩ ⟨⟨false, 1455975157246361043⟩, ⟨false, 1455975157246361043⟩⟩ ⟨⟨false, 4989422348474743⟩, ⟨false, 4989422348474743⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_32B0.highPanels)) = [])))))))))
    supOwnB0_32B0_fin

private theorem supOwnB0_32G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨211, 200⟩ ⟨423, 400⟩ ⟨3, 1⟩ ⟨490538333, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2350318878174051255⟩ supOwnB0_32G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_32G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_32B0] at hsc
  cases hsc with
  | head => exact supOwnB0_32B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_32Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_32Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_32_head supOwnB0_32_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_32G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_32G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_33_dbase :
    computeStripDBaseHi supOwnB0_33Strip.rhoLo supOwnB0_33Strip.rhoHi supOwnB0_33Strip.R
      supOwnB0_33Strip.bRhoHiHi supOwnB0_33Strip.bRhoLoHi supOwnB0_33Strip.sRhoLo = some ⟨false, 2352265252940265084⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_33Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_33G0_head :
    checkSupportHGroupHeader ⟨53, 50⟩ supOwnB0_33G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_33B0_bds :
    computeSubcellBounds ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ ⟨980264877, 1000000000⟩ ⟨false, 2352265252940265084⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ supOwnB0_33B0 =
      some (⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩, ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩, ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩, ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_33B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57192331897054⟩, ⟨false, 26922934901385721⟩), (⟨false, 60897257190639⟩, ⟨false, 26895479030130051⟩), (⟨false, 64588947460672⟩, ⟨false, 26868071313314288⟩), (⟨false, 68267446540240⟩, ⟨false, 26840711651531366⟩), (⟨false, 71932798119250⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_33B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4145956275456105⟩, ⟨false, 71051494892337873⟩), (⟨false, 4247154478146291⟩, ⟨false, 69351699169401412⟩), (⟨false, 4335633705307959⟩, ⟨false, 67716493202414355⟩), (⟨false, 4412466752355296⟩, ⟨false, 66142864298708651⟩), (⟨false, 4478668161628991⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_33B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3387003232585327⟩, ⟨false, 10970213446367635⟩), (⟨false, 3221390773182814⟩, ⟨false, 9866675145805611⟩), (⟨false, 3053879955704252⟩, ⟨false, 8878905893198772⟩), (⟨false, 2886911635544139⟩, ⟨false, 7994246461656374⟩), (⟨false, 2722378345369600⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_33B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1607270110613483⟩, ⟨false, 2354656356083646⟩), (⟨false, 1382886909042589⟩, ⟨false, 1926163293723454⟩), (⟨false, 1186624267528475⟩, ⟨false, 1577128279802553⟩), (⟨false, 1015905814248874⟩, ⟨false, 1292527219318846⟩), (⟨false, 868080891420551⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_33B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 395428502087372⟩, ⟨false, 314472891415776⟩), (⟨false, 298027796534640⟩, ⟨false, 226880612878071⟩), (⟨false, 224174759304616⟩, ⟨false, 163912709000205⟩), (⟨false, 168353689304640⟩, ⟨false, 118579255003646⟩), (⟨false, 126269315226178⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_33B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10955530995718⟩, ⟨false, 6297076620313⟩, ⟨false, 3631137208593⟩, ⟨false, 2099930556456⟩, ⟨false, 1217606206499⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_33B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 1530681748⟩, ⟨false, 504054284⟩, ⟨false, 166875010⟩, ⟨false, 55512188⟩, ⟨false, 18546499⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_33B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 25726911818⟩, ⟨false, 11516309847⟩, ⟨false, 5296647352⟩, ⟨false, 2498824567⟩, ⟨false, 1206235623⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c
      ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_33B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8671609034238846⟩, ⟨false, 8174304850586447⟩, ⟨false, 7735362975956203⟩, ⟨false, 7344547504002710⟩, ⟨false, 6994150556071198⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_33B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ ⟨980264877, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ supOwnB0_33B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 57192331897054⟩, ⟨false, 26922934901385721⟩), (⟨false, 60897257190639⟩, ⟨false, 26895479030130051⟩), (⟨false, 64588947460672⟩, ⟨false, 26868071313314288⟩), (⟨false, 68267446540240⟩, ⟨false, 26840711651531366⟩), (⟨false, 71932798119250⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4145956275456105⟩, ⟨false, 71051494892337873⟩), (⟨false, 4247154478146291⟩, ⟨false, 69351699169401412⟩), (⟨false, 4335633705307959⟩, ⟨false, 67716493202414355⟩), (⟨false, 4412466752355296⟩, ⟨false, 66142864298708651⟩), (⟨false, 4478668161628991⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3387003232585327⟩, ⟨false, 10970213446367635⟩), (⟨false, 3221390773182814⟩, ⟨false, 9866675145805611⟩), (⟨false, 3053879955704252⟩, ⟨false, 8878905893198772⟩), (⟨false, 2886911635544139⟩, ⟨false, 7994246461656374⟩), (⟨false, 2722378345369600⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1607270110613483⟩, ⟨false, 2354656356083646⟩), (⟨false, 1382886909042589⟩, ⟨false, 1926163293723454⟩), (⟨false, 1186624267528475⟩, ⟨false, 1577128279802553⟩), (⟨false, 1015905814248874⟩, ⟨false, 1292527219318846⟩), (⟨false, 868080891420551⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 395428502087372⟩, ⟨false, 314472891415776⟩), (⟨false, 298027796534640⟩, ⟨false, 226880612878071⟩), (⟨false, 224174759304616⟩, ⟨false, 163912709000205⟩), (⟨false, 168353689304640⟩, ⟨false, 118579255003646⟩), (⟨false, 126269315226178⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 10955530995718⟩, ⟨false, 6297076620313⟩, ⟨false, 3631137208593⟩, ⟨false, 2099930556456⟩, ⟨false, 1217606206499⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 1530681748⟩, ⟨false, 504054284⟩, ⟨false, 166875010⟩, ⟨false, 55512188⟩, ⟨false, 18546499⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 25726911818⟩, ⟨false, 11516309847⟩, ⟨false, 5296647352⟩, ⟨false, 2498824567⟩, ⟨false, 1206235623⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8671609034238846⟩, ⟨false, 8174304850586447⟩, ⟨false, 7735362975956203⟩, ⟨false, 7344547504002710⟩, ⟨false, 6994150556071198⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_33B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ ⟨980264877, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2352265252940265084⟩ ⟨94339, 100000⟩ ⟨1, 1⟩ supOwnB0_33B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_33B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_33B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_33B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_33B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_33B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_33B0.lowPanels) (congrArg₂ List.append supOwnB0_33B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 77502658571419539⟩, ⟨false, 77502658571419539⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_33B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_33B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_33B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_33B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_33B0.highPanels) (congrArg₂ List.append supOwnB0_33B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ supOwnB0_33B0.c ⟨⟨false, 2352265252940265084⟩, ⟨false, 2352265252940265084⟩⟩ ⟨⟨false, 1469151403013296435⟩, ⟨false, 1469151403013296435⟩⟩ ⟨⟨false, 5209948866108051⟩, ⟨false, 5209948866108051⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_33B0.highPanels)) = [])))))))))
    supOwnB0_33B0_fin

private theorem supOwnB0_33G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨423, 400⟩ ⟨53, 50⟩ ⟨3, 1⟩ ⟨980264877, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2352265252940265084⟩ supOwnB0_33G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_33G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_33B0] at hsc
  cases hsc with
  | head => exact supOwnB0_33B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_33Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_33Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_33_head supOwnB0_33_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_33G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_33G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_34_dbase :
    computeStripDBaseHi supOwnB0_34Strip.rhoLo supOwnB0_34Strip.rhoHi supOwnB0_34Strip.R
      supOwnB0_34Strip.bRhoHiHi supOwnB0_34Strip.bRhoLoHi supOwnB0_34Strip.sRhoLo = some ⟨false, 2356161139572106779⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_34Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_34G0_head :
    checkSupportHGroupHeader ⟨213, 200⟩ supOwnB0_34G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_34B0_bds :
    computeSubcellBounds ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ ⟨48932201, 50000000⟩ ⟨false, 2356161139572106779⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ supOwnB0_34B0 =
      some (⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩, ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩, ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩, ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_34B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 58428087207497⟩, ⟨false, 26928237348517837⟩), (⟨false, 62214476937347⟩, ⟨false, 26901125115767445⟩), (⟨false, 65987515631643⟩, ⟨false, 26874059826696208⟩), (⟨false, 69747246939556⟩, ⟨false, 26847041385638360⟩), (⟨false, 73493714369526⟩, ⟨false, 26820069697138105⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_34B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4247160127438811⟩, ⟨false, 71387124687428612⟩), (⟨false, 4352951951593855⟩, ⟨false, 69696114087113714⟩), (⟨false, 4445753435588454⟩, ⟨false, 68068651832140837⟩), (⟨false, 4526646333610048⟩, ⟨false, 66501858786013439⟩), (⟨false, 4596652815391789⟩, ⟨false, 64992795335539420⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_34B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3177418799081124⟩, ⟨false, 10556683745697177⟩), (⟨false, 3039551968270161⟩, ⟨false, 9534142062232049⟩), (⟨false, 2897685979343854⟩, ⟨false, 8614151478859515⟩), (⟨false, 2754184430718149⟩, ⟨false, 7786068185856466⟩), (⟨false, 2610936219851749⟩, ⟨false, 7040389627007817⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_34B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 1770839251632597⟩, ⟨false, 2848308972910454⟩), (⟨false, 1554782187090732⟩, ⟨false, 2371649885791810⟩), (⟨false, 1360934715807818⟩, ⟨false, 1976131784714295⟩), (⟨false, 1188152137341395⟩, ⟨false, 1647698950716668⟩), (⟨false, 1034979359432062⟩, ⟨false, 1374773451505118⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_34B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 583104166750129⟩, ⟨false, 530915502014953⟩), (⟨false, 457500093342152⟩, ⟨false, 397886068300942⟩), (⟨false, 357997402386527⟩, ⟨false, 298494988556452⟩), (⟨false, 279506817280265⟩, ⟨false, 224155511431702⟩), (⟨false, 217809726389494⟩, ⟨false, 168494147754876⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_34B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 43926149424302⟩, ⟨false, 27379823194411⟩, ⟨false, 17119530971690⟩, ⟨false, 10734284008002⟩, ⟨false, 6747763894228⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_34B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 7946517780⟩, ⟨false, 2923508492⟩, ⟨false, 1080517989⟩, ⟨false, 400999576⟩, ⟨false, 149369386⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_34B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 26393900892⟩, ⟨false, 12020654700⟩, ⟨false, 5636310907⟩, ⟨false, 2712873049⟩, ⟨false, 1335482689⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c
      ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_34B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8178301744816337⟩, ⟨false, 7692485733047039⟩, ⟨false, 7264095359948761⟩, ⟨false, 6882967958178939⟩, ⟨false, 6541618670191869⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_34B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ ⟨48932201, 50000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ supOwnB0_34B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 58428087207497⟩, ⟨false, 26928237348517837⟩), (⟨false, 62214476937347⟩, ⟨false, 26901125115767445⟩), (⟨false, 65987515631643⟩, ⟨false, 26874059826696208⟩), (⟨false, 69747246939556⟩, ⟨false, 26847041385638360⟩), (⟨false, 73493714369526⟩, ⟨false, 26820069697138105⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4247160127438811⟩, ⟨false, 71387124687428612⟩), (⟨false, 4352951951593855⟩, ⟨false, 69696114087113714⟩), (⟨false, 4445753435588454⟩, ⟨false, 68068651832140837⟩), (⟨false, 4526646333610048⟩, ⟨false, 66501858786013439⟩), (⟨false, 4596652815391789⟩, ⟨false, 64992795335539420⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 3177418799081124⟩, ⟨false, 10556683745697177⟩), (⟨false, 3039551968270161⟩, ⟨false, 9534142062232049⟩), (⟨false, 2897685979343854⟩, ⟨false, 8614151478859515⟩), (⟨false, 2754184430718149⟩, ⟨false, 7786068185856466⟩), (⟨false, 2610936219851749⟩, ⟨false, 7040389627007817⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 1770839251632597⟩, ⟨false, 2848308972910454⟩), (⟨false, 1554782187090732⟩, ⟨false, 2371649885791810⟩), (⟨false, 1360934715807818⟩, ⟨false, 1976131784714295⟩), (⟨false, 1188152137341395⟩, ⟨false, 1647698950716668⟩), (⟨false, 1034979359432062⟩, ⟨false, 1374773451505118⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 583104166750129⟩, ⟨false, 530915502014953⟩), (⟨false, 457500093342152⟩, ⟨false, 397886068300942⟩), (⟨false, 357997402386527⟩, ⟨false, 298494988556452⟩), (⟨false, 279506817280265⟩, ⟨false, 224155511431702⟩), (⟨false, 217809726389494⟩, ⟨false, 168494147754876⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 43926149424302⟩, ⟨false, 27379823194411⟩, ⟨false, 17119530971690⟩, ⟨false, 10734284008002⟩, ⟨false, 6747763894228⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 7946517780⟩, ⟨false, 2923508492⟩, ⟨false, 1080517989⟩, ⟨false, 400999576⟩, ⟨false, 149369386⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 26393900892⟩, ⟨false, 12020654700⟩, ⟨false, 5636310907⟩, ⟨false, 2712873049⟩, ⟨false, 1335482689⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8178301744816337⟩, ⟨false, 7692485733047039⟩, ⟨false, 7264095359948761⟩, ⟨false, 6882967958178939⟩, ⟨false, 6541618670191869⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_34B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ ⟨48932201, 50000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2356161139572106779⟩ ⟨11737, 12500⟩ ⟨1, 1⟩ supOwnB0_34B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_34B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_34B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_34B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_34B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_34B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_34B0.lowPanels) (congrArg₂ List.append supOwnB0_34B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 80723005331741580⟩, ⟨false, 80723005331741580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_34B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_34B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_34B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_34B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_34B0.highPanels) (congrArg₂ List.append supOwnB0_34B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ supOwnB0_34B0.c ⟨⟨false, 2356161139572106779⟩, ⟨false, 2356161139572106779⟩⟩ ⟨⟨false, 1495503894547167224⟩, ⟨false, 1495503894547167224⟩⟩ ⟨⟨false, 5651905670725123⟩, ⟨false, 5651905670725123⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_34B0.highPanels)) = [])))))))))
    supOwnB0_34B0_fin

private theorem supOwnB0_34G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨53, 50⟩ ⟨213, 200⟩ ⟨3, 1⟩ ⟨48932201, 50000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2356161139572106779⟩ supOwnB0_34G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_34G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_34B0] at hsc
  cases hsc with
  | head => exact supOwnB0_34B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_34Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_34Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_34_head supOwnB0_34_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_34G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_34G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_35_dbase :
    computeStripDBaseHi supOwnB0_35Strip.rhoLo supOwnB0_35Strip.rhoHi supOwnB0_35Strip.R
      supOwnB0_35Strip.bRhoHiHi supOwnB0_35Strip.bRhoLoHi supOwnB0_35Strip.sRhoLo = some ⟨false, 2360061202085638160⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_35Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_35G0_head :
    checkSupportHGroupHeader ⟨107, 100⟩ supOwnB0_35G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_35B0_bds :
    computeSubcellBounds ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ ⟨195405357, 200000000⟩ ⟨false, 2360061202085638160⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ supOwnB0_35B0 =
      some (⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩, ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩, ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩, ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_35B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61835612992907⟩, ⟨false, 26922934901385721⟩), (⟨false, 65841337808095⟩, ⟨false, 26895479030130051⟩), (⟨false, 69832753983993⟩, ⟨false, 26868071313314288⟩), (⟨false, 73809908910155⟩, ⟨false, 26840711651531366⟩), (⟨false, 77772849821378⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_35B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4450132209843924⟩, ⟨false, 71051494892337873⟩), (⟨false, 4559077871885361⟩, ⟨false, 69351699169401412⟩), (⟨false, 4654384770304975⟩, ⟨false, 67716493202414355⟩), (⟨false, 4737201855798268⟩, ⟨false, 66142864298708651⟩), (⟨false, 4808613529420223⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_35B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3597645246779028⟩, ⟨false, 10970213446367635⟩), (⟨false, 3422003631746469⟩, ⟨false, 9866675145805611⟩), (⟨false, 3244312662951708⟩, ⟨false, 8878905893198772⟩), (⟨false, 3067165904060412⟩, ⟨false, 7994246461656374⟩), (⟨false, 2892575184608084⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_35B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1692873524580456⟩, ⟨false, 2354656356083646⟩), (⟨false, 1456536021632767⟩, ⟨false, 1926163293723454⟩), (⟨false, 1249811431935894⟩, ⟨false, 1577128279802553⟩), (⟨false, 1069989140084761⟩, ⟨false, 1292527219318846⟩), (⟨false, 914279309813298⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_35B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 418340173393361⟩, ⟨false, 314472891415776⟩), (⟨false, 315481856267690⟩, ⟨false, 226880612878071⟩), (⟨false, 237439228940885⟩, ⟨false, 163912709000205⟩), (⟨false, 178414114626269⟩, ⟨false, 118579255003646⟩), (⟨false, 133829698913932⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_35B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 11594578708087⟩, ⟨false, 6682828788983⟩, ⟨false, 3864264402853⟩, ⟨false, 2240963202463⟩, ⟨false, 1303000976321⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_35B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2348413897⟩, ⟨false, 785832006⟩, ⟨false, 264394442⟩, ⟨false, 89400866⟩, ⟨false, 30367802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_35B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 36260858553⟩, ⟨false, 16292287551⟩, ⟨false, 7508991920⟩, ⟨false, 3547461518⟩, ⟨false, 1715134251⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c
      ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_35B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9123357435152723⟩, ⟨false, 8608079844697560⟩, ⟨false, 8153131902018420⟩, ⟨false, 7748806988476610⟩, ⟨false, 7386513449853687⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_35B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ ⟨195405357, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ supOwnB0_35B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 61835612992907⟩, ⟨false, 26922934901385721⟩), (⟨false, 65841337808095⟩, ⟨false, 26895479030130051⟩), (⟨false, 69832753983993⟩, ⟨false, 26868071313314288⟩), (⟨false, 73809908910155⟩, ⟨false, 26840711651531366⟩), (⟨false, 77772849821378⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4450132209843924⟩, ⟨false, 71051494892337873⟩), (⟨false, 4559077871885361⟩, ⟨false, 69351699169401412⟩), (⟨false, 4654384770304975⟩, ⟨false, 67716493202414355⟩), (⟨false, 4737201855798268⟩, ⟨false, 66142864298708651⟩), (⟨false, 4808613529420223⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3597645246779028⟩, ⟨false, 10970213446367635⟩), (⟨false, 3422003631746469⟩, ⟨false, 9866675145805611⟩), (⟨false, 3244312662951708⟩, ⟨false, 8878905893198772⟩), (⟨false, 3067165904060412⟩, ⟨false, 7994246461656374⟩), (⟨false, 2892575184608084⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1692873524580456⟩, ⟨false, 2354656356083646⟩), (⟨false, 1456536021632767⟩, ⟨false, 1926163293723454⟩), (⟨false, 1249811431935894⟩, ⟨false, 1577128279802553⟩), (⟨false, 1069989140084761⟩, ⟨false, 1292527219318846⟩), (⟨false, 914279309813298⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 418340173393361⟩, ⟨false, 314472891415776⟩), (⟨false, 315481856267690⟩, ⟨false, 226880612878071⟩), (⟨false, 237439228940885⟩, ⟨false, 163912709000205⟩), (⟨false, 178414114626269⟩, ⟨false, 118579255003646⟩), (⟨false, 133829698913932⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 11594578708087⟩, ⟨false, 6682828788983⟩, ⟨false, 3864264402853⟩, ⟨false, 2240963202463⟩, ⟨false, 1303000976321⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2348413897⟩, ⟨false, 785832006⟩, ⟨false, 264394442⟩, ⟨false, 89400866⟩, ⟨false, 30367802⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 36260858553⟩, ⟨false, 16292287551⟩, ⟨false, 7508991920⟩, ⟨false, 3547461518⟩, ⟨false, 1715134251⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9123357435152723⟩, ⟨false, 8608079844697560⟩, ⟨false, 8153131902018420⟩, ⟨false, 7748806988476610⟩, ⟨false, 7386513449853687⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_35B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ ⟨195405357, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2360061202085638160⟩ ⟨93457, 100000⟩ ⟨1, 1⟩ supOwnB0_35B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_35B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_35B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_35B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_35B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_35B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_35B0.lowPanels) (congrArg₂ List.append supOwnB0_35B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 83828013887447228⟩, ⟨false, 83828013887447228⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_35B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_35B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_35B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_35B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_35B0.highPanels) (congrArg₂ List.append supOwnB0_35B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ supOwnB0_35B0.c ⟨⟨false, 2360061202085638160⟩, ⟨false, 2360061202085638160⟩⟩ ⟨⟨false, 1521856386081038013⟩, ⟨false, 1521856386081038013⟩⟩ ⟨⟨false, 6095068817985436⟩, ⟨false, 6095068817985436⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_35B0.highPanels)) = [])))))))))
    supOwnB0_35B0_fin

private theorem supOwnB0_35G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨213, 200⟩ ⟨107, 100⟩ ⟨3, 1⟩ ⟨195405357, 200000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2360061202085638160⟩ supOwnB0_35G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_35G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_35B0] at hsc
  cases hsc with
  | head => exact supOwnB0_35B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_35Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_35Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_35_head supOwnB0_35_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_35G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_35G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_36_dbase :
    computeStripDBaseHi supOwnB0_36Strip.rhoLo supOwnB0_36Strip.rhoHi supOwnB0_36Strip.R
      supOwnB0_36Strip.bRhoHiHi supOwnB0_36Strip.bRhoLoHi supOwnB0_36Strip.sRhoLo = some ⟨false, 2363965433563330199⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_36Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_36G0_head :
    checkSupportHGroupHeader ⟨43, 40⟩ supOwnB0_36G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_36B0_bds :
    computeSubcellBounds ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ ⟨487706583, 500000000⟩ ⟨false, 2363965433563330199⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ supOwnB0_36B0 =
      some (⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩, ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩, ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩, ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_36B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 64039597834494⟩, ⟨false, 26922934901385721⟩), (⟨false, 68188100497897⟩, ⟨false, 26895479030130051⟩), (⟨false, 72321784920561⟩, ⟨false, 26868071313314288⟩), (⟨false, 76440700180099⟩, ⟨false, 26840711651531366⟩), (⟨false, 80544895193843⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_36B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4594800447252669⟩, ⟨false, 71051494892337873⟩), (⟨false, 4707430848937567⟩, ⟨false, 69351699169401412⟩), (⟨false, 4805984656042544⟩, ⟨false, 67716493202414355⟩), (⟨false, 4891647396058364⟩, ⟨false, 66142864298708651⟩), (⟨false, 4965536605733839⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_36B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3698159924272330⟩, ⟨false, 10970213446367635⟩), (⟨false, 3517741461243607⟩, ⟨false, 9866675145805611⟩), (⟨false, 3335200247389189⟩, ⟨false, 8878905893198772⟩), (⟨false, 3153202790700565⟩, ⟨false, 7994246461656374⟩), (⟨false, 2973817965227144⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_36B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1733782806716809⟩, ⟨false, 2354656356083646⟩), (⟨false, 1491740245967167⟩, ⟨false, 1926163293723454⟩), (⟨false, 1280021491917656⟩, ⟨false, 1577128279802553⟩), (⟨false, 1095852233920397⟩, ⟨false, 1292527219318846⟩), (⟨false, 936376516068424⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_36B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 429677331700368⟩, ⟨false, 314472891415776⟩), (⟨false, 324126383902657⟩, ⟨false, 226880612878071⟩), (⟨false, 244014558890159⟩, ⟨false, 163912709000205⟩), (⟨false, 183375802566468⟩, ⟨false, 118579255003646⟩), (⟨false, 137537294832100⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_36B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 11928139715055⟩, ⟨false, 6884556413259⟩, ⟨false, 3986408867917⟩, ⟨false, 2314997554773⟩, ⟨false, 1347915424031⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_36B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2919111267⟩, ⟨false, 984537761⟩, ⟨false, 333836690⟩, ⟨false, 113759325⟩, ⟨false, 38943124⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_36B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 43029948134⟩, ⟨false, 19388945054⟩, ⟨false, 8953349711⟩, ⟨false, 4235481889⟩, ⟨false, 2050159997⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c
      ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_36B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9359461740747441⟩, ⟨false, 8834127928541401⟩, ⟨false, 8370295225477783⟩, ⟨false, 7958490956966087⟩, ⟨false, 7589657852708598⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_36B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ ⟨487706583, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ supOwnB0_36B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 64039597834494⟩, ⟨false, 26922934901385721⟩), (⟨false, 68188100497897⟩, ⟨false, 26895479030130051⟩), (⟨false, 72321784920561⟩, ⟨false, 26868071313314288⟩), (⟨false, 76440700180099⟩, ⟨false, 26840711651531366⟩), (⟨false, 80544895193843⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4594800447252669⟩, ⟨false, 71051494892337873⟩), (⟨false, 4707430848937567⟩, ⟨false, 69351699169401412⟩), (⟨false, 4805984656042544⟩, ⟨false, 67716493202414355⟩), (⟨false, 4891647396058364⟩, ⟨false, 66142864298708651⟩), (⟨false, 4965536605733839⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3698159924272330⟩, ⟨false, 10970213446367635⟩), (⟨false, 3517741461243607⟩, ⟨false, 9866675145805611⟩), (⟨false, 3335200247389189⟩, ⟨false, 8878905893198772⟩), (⟨false, 3153202790700565⟩, ⟨false, 7994246461656374⟩), (⟨false, 2973817965227144⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1733782806716809⟩, ⟨false, 2354656356083646⟩), (⟨false, 1491740245967167⟩, ⟨false, 1926163293723454⟩), (⟨false, 1280021491917656⟩, ⟨false, 1577128279802553⟩), (⟨false, 1095852233920397⟩, ⟨false, 1292527219318846⟩), (⟨false, 936376516068424⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 429677331700368⟩, ⟨false, 314472891415776⟩), (⟨false, 324126383902657⟩, ⟨false, 226880612878071⟩), (⟨false, 244014558890159⟩, ⟨false, 163912709000205⟩), (⟨false, 183375802566468⟩, ⟨false, 118579255003646⟩), (⟨false, 137537294832100⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 11928139715055⟩, ⟨false, 6884556413259⟩, ⟨false, 3986408867917⟩, ⟨false, 2314997554773⟩, ⟨false, 1347915424031⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 2919111267⟩, ⟨false, 984537761⟩, ⟨false, 333836690⟩, ⟨false, 113759325⟩, ⟨false, 38943124⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 43029948134⟩, ⟨false, 19388945054⟩, ⟨false, 8953349711⟩, ⟨false, 4235481889⟩, ⟨false, 2050159997⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9359461740747441⟩, ⟨false, 8834127928541401⟩, ⟨false, 8370295225477783⟩, ⟨false, 7958490956966087⟩, ⟨false, 7589657852708598⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_36B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ ⟨487706583, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2363965433563330199⟩ ⟨93023, 100000⟩ ⟨1, 1⟩ supOwnB0_36B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_36B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_36B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_36B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_36B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_36B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_36B0.lowPanels) (congrArg₂ List.append supOwnB0_36B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 86830068427266330⟩, ⟨false, 86830068427266330⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_36B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_36B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_36B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_36B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_36B0.highPanels) (congrArg₂ List.append supOwnB0_36B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ supOwnB0_36B0.c ⟨⟨false, 2363965433563330199⟩, ⟨false, 2363965433563330199⟩⟩ ⟨⟨false, 1548208877614908801⟩, ⟨false, 1548208877614908801⟩⟩ ⟨⟨false, 6539439808310934⟩, ⟨false, 6539439808310934⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_36B0.highPanels)) = [])))))))))
    supOwnB0_36B0_fin

private theorem supOwnB0_36G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨107, 100⟩ ⟨43, 40⟩ ⟨3, 1⟩ ⟨487706583, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2363965433563330199⟩ supOwnB0_36G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_36G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_36B0] at hsc
  cases hsc with
  | head => exact supOwnB0_36B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_36Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_36Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_36_head supOwnB0_36_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_36G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_36G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_37_dbase :
    computeStripDBaseHi supOwnB0_37Strip.rhoLo supOwnB0_37Strip.rhoHi supOwnB0_37Strip.R
      supOwnB0_37Strip.bRhoHiHi supOwnB0_37Strip.bRhoLoHi supOwnB0_37Strip.sRhoLo = some ⟨false, 2367873827087653869⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_37Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_37G0_head :
    checkSupportHGroupHeader ⟨27, 25⟩ supOwnB0_37G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_37B0_bds :
    computeSubcellBounds ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ ⟨973803157, 1000000000⟩ ⟨false, 2367873827087653869⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ supOwnB0_37B0 =
      some (⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩, ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩, ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩, ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_37B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 66175923294644⟩, ⟨false, 26922934901385721⟩), (⟨false, 70462820643422⟩, ⟨false, 26895479030130051⟩), (⟨false, 74734405784846⟩, ⟨false, 26868071313314288⟩), (⟨false, 78990729432768⟩, ⟨false, 26840711651531366⟩), (⟨false, 83231842135401⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_37B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4735438079225057⟩, ⟨false, 71051494892337873⟩), (⟨false, 4851646930242283⟩, ⟨false, 69351699169401412⟩), (⟨false, 4953353377229271⟩, ⟨false, 67716493202414355⟩), (⟨false, 5041778513806099⟩, ⟨false, 66142864298708651⟩), (⟨false, 5118072386869505⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_37B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3796336444975312⟩, ⟨false, 10970213446367635⟩), (⟨false, 3611250475926794⟩, ⟨false, 9866675145805611⟩), (⟨false, 3423970120884787⟩, ⟨false, 8878905893198772⟩), (⟨false, 3237233167922165⟩, ⟨false, 7994246461656374⟩), (⟨false, 3053164222702249⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_37B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1773631414077260⟩, ⟨false, 2354656356083646⟩), (⟨false, 1526030419279260⟩, ⟨false, 1926163293723454⟩), (⟨false, 1309447301514027⟩, ⟨false, 1577128279802553⟩), (⟨false, 1121044941995681⟩, ⟨false, 1292527219318846⟩), (⟨false, 957902468978440⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_37B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 440929410305840⟩, ⟨false, 314472891415776⟩), (⟨false, 332696643772157⟩, ⟨false, 226880612878071⟩), (⟨false, 250525357113057⟩, ⟨false, 163912709000205⟩), (⟨false, 188244955612547⟩, ⟨false, 118579255003646⟩), (⟨false, 141172050544875⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_37B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12271443298246⟩, ⟨false, 7092436055787⟩, ⟨false, 4112437645566⟩, ⟨false, 2391484017311⟩, ⟨false, 1394377487033⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_37B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 3638077899⟩, ⟨false, 1236990069⟩, ⟨false, 422746102⟩, ⟨false, 145170839⟩, ⟨false, 50076603⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_37B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 50971082724⟩, ⟨false, 23055666097⟩, ⟨false, 10676274462⟩, ⟨false, 5060784999⟩, ⟨false, 2453642970⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c
      ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_37B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9603996844663248⟩, ⟨false, 9067729171365797⟩, ⟨false, 8594462449351868⟩, ⟨false, 8174345015709725⟩, ⟨false, 7798436754196413⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_37B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ ⟨973803157, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ supOwnB0_37B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 66175923294644⟩, ⟨false, 26922934901385721⟩), (⟨false, 70462820643422⟩, ⟨false, 26895479030130051⟩), (⟨false, 74734405784846⟩, ⟨false, 26868071313314288⟩), (⟨false, 78990729432768⟩, ⟨false, 26840711651531366⟩), (⟨false, 83231842135401⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4735438079225057⟩, ⟨false, 71051494892337873⟩), (⟨false, 4851646930242283⟩, ⟨false, 69351699169401412⟩), (⟨false, 4953353377229271⟩, ⟨false, 67716493202414355⟩), (⟨false, 5041778513806099⟩, ⟨false, 66142864298708651⟩), (⟨false, 5118072386869505⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3796336444975312⟩, ⟨false, 10970213446367635⟩), (⟨false, 3611250475926794⟩, ⟨false, 9866675145805611⟩), (⟨false, 3423970120884787⟩, ⟨false, 8878905893198772⟩), (⟨false, 3237233167922165⟩, ⟨false, 7994246461656374⟩), (⟨false, 3053164222702249⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1773631414077260⟩, ⟨false, 2354656356083646⟩), (⟨false, 1526030419279260⟩, ⟨false, 1926163293723454⟩), (⟨false, 1309447301514027⟩, ⟨false, 1577128279802553⟩), (⟨false, 1121044941995681⟩, ⟨false, 1292527219318846⟩), (⟨false, 957902468978440⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 440929410305840⟩, ⟨false, 314472891415776⟩), (⟨false, 332696643772157⟩, ⟨false, 226880612878071⟩), (⟨false, 250525357113057⟩, ⟨false, 163912709000205⟩), (⟨false, 188244955612547⟩, ⟨false, 118579255003646⟩), (⟨false, 141172050544875⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12271443298246⟩, ⟨false, 7092436055787⟩, ⟨false, 4112437645566⟩, ⟨false, 2391484017311⟩, ⟨false, 1394377487033⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 3638077899⟩, ⟨false, 1236990069⟩, ⟨false, 422746102⟩, ⟨false, 145170839⟩, ⟨false, 50076603⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 50971082724⟩, ⟨false, 23055666097⟩, ⟨false, 10676274462⟩, ⟨false, 5060784999⟩, ⟨false, 2453642970⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9603996844663248⟩, ⟨false, 9067729171365797⟩, ⟨false, 8594462449351868⟩, ⟨false, 8174345015709725⟩, ⟨false, 7798436754196413⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_37B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ ⟨973803157, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2367873827087653869⟩ ⟨5787, 6250⟩ ⟨1, 1⟩ supOwnB0_37B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_37B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_37B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_37B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_37B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_37B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_37B0.lowPanels) (congrArg₂ List.append supOwnB0_37B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 89739511510852821⟩, ⟨false, 89739511510852821⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_37B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_37B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_37B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_37B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_37B0.highPanels) (congrArg₂ List.append supOwnB0_37B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ supOwnB0_37B0.c ⟨⟨false, 2367873827087653869⟩, ⟨false, 2367873827087653869⟩⟩ ⟨⟨false, 1574561369148779590⟩, ⟨false, 1574561369148779590⟩⟩ ⟨⟨false, 6985020137127781⟩, ⟨false, 6985020137127781⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_37B0.highPanels)) = [])))))))))
    supOwnB0_37B0_fin

private theorem supOwnB0_37G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨43, 40⟩ ⟨27, 25⟩ ⟨3, 1⟩ ⟨973803157, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2367873827087653869⟩ supOwnB0_37G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_37G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_37B0] at hsc
  cases hsc with
  | head => exact supOwnB0_37B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_37Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_37Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_37_head supOwnB0_37_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_37G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_37G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_38_dbase :
    computeStripDBaseHi supOwnB0_38Strip.rhoLo supOwnB0_38Strip.rhoHi supOwnB0_38Strip.R
      supOwnB0_38Strip.bRhoHiHi supOwnB0_38Strip.bRhoLoHi supOwnB0_38Strip.sRhoLo = some ⟨false, 2371786374588158637⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_38Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_38G0_head :
    checkSupportHGroupHeader ⟨217, 200⟩ supOwnB0_38G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_38B0_bds :
    computeSubcellBounds ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ ⟨972196751, 1000000000⟩ ⟨false, 2371786374588158637⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ supOwnB0_38B0 =
      some (⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩, ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩, ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩, ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_38B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 68250950366672⟩, ⟨false, 26922934901385721⟩), (⟨false, 72672271329324⟩, ⟨false, 26895479030130051⟩), (⟨false, 77077800283973⟩, ⟨false, 26868071313314288⟩), (⟨false, 81467589533761⟩, ⟨false, 26840711651531366⟩), (⟨false, 85841691210984⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_38B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4872396240402793⟩, ⟨false, 71051494892337873⟩), (⟨false, 4992087030628845⟩, ⟨false, 69351699169401412⟩), (⟨false, 5096860184112343⟩, ⟨false, 67716493202414355⟩), (⟨false, 5187972047772404⟩, ⟨false, 66142864298708651⟩), (⟨false, 5266604266295008⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_38B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3892353727539977⟩, ⟨false, 10970213446367635⟩), (⟨false, 3702701454119480⟩, ⟨false, 9866675145805611⟩), (⟨false, 3510784756994133⟩, ⟨false, 8878905893198772⟩), (⟨false, 3319411170187001⟩, ⟨false, 7994246461656374⟩), (⟨false, 3130759817966220⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_38B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1812625153039435⟩, ⟨false, 2354656356083646⟩), (⟨false, 1559610280490738⟩, ⟨false, 1926163293723454⟩), (⟨false, 1338282455493337⟩, ⟨false, 1577128279802553⟩), (⟨false, 1145745896802502⟩, ⟨false, 1292527219318846⟩), (⟨false, 979018379034722⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_38B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 451967610911087⟩, ⟨false, 314472891415776⟩), (⟨false, 341104279606829⟩, ⟨false, 226880612878071⟩), (⟨false, 256885176069721⟩, ⟨false, 163912709000205⟩), (⟨false, 192980224928590⟩, ⟨false, 118579255003646⟩), (⟨false, 144696729802519⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_38B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12624787312251⟩, ⟨false, 7306662409551⟩, ⟨false, 4242477905841⟩, ⟨false, 2470505616472⟩, ⟨false, 1442441348103⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_38B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 4546788862⟩, ⟨false, 1559133125⟩, ⟨false, 537194410⟩, ⟨false, 185931170⟩, ⟨false, 64631766⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_38B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 60291448433⟩, ⟨false, 27387693261⟩, ⟨false, 12723202434⟩, ⟨false, 6045764787⟩, ⟨false, 2936934248⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c
      ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_38B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9858548813226387⟩, ⟨false, 9310348174678225⟩, ⟨false, 8826846233939867⟩, ⟨false, 8397584336827077⟩, ⟨false, 8013944699778239⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_38B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ ⟨972196751, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ supOwnB0_38B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 68250950366672⟩, ⟨false, 26922934901385721⟩), (⟨false, 72672271329324⟩, ⟨false, 26895479030130051⟩), (⟨false, 77077800283973⟩, ⟨false, 26868071313314288⟩), (⟨false, 81467589533761⟩, ⟨false, 26840711651531366⟩), (⟨false, 85841691210984⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 4872396240402793⟩, ⟨false, 71051494892337873⟩), (⟨false, 4992087030628845⟩, ⟨false, 69351699169401412⟩), (⟨false, 5096860184112343⟩, ⟨false, 67716493202414355⟩), (⟨false, 5187972047772404⟩, ⟨false, 66142864298708651⟩), (⟨false, 5266604266295008⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3892353727539977⟩, ⟨false, 10970213446367635⟩), (⟨false, 3702701454119480⟩, ⟨false, 9866675145805611⟩), (⟨false, 3510784756994133⟩, ⟨false, 8878905893198772⟩), (⟨false, 3319411170187001⟩, ⟨false, 7994246461656374⟩), (⟨false, 3130759817966220⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1812625153039435⟩, ⟨false, 2354656356083646⟩), (⟨false, 1559610280490738⟩, ⟨false, 1926163293723454⟩), (⟨false, 1338282455493337⟩, ⟨false, 1577128279802553⟩), (⟨false, 1145745896802502⟩, ⟨false, 1292527219318846⟩), (⟨false, 979018379034722⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 451967610911087⟩, ⟨false, 314472891415776⟩), (⟨false, 341104279606829⟩, ⟨false, 226880612878071⟩), (⟨false, 256885176069721⟩, ⟨false, 163912709000205⟩), (⟨false, 192980224928590⟩, ⟨false, 118579255003646⟩), (⟨false, 144696729802519⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12624787312251⟩, ⟨false, 7306662409551⟩, ⟨false, 4242477905841⟩, ⟨false, 2470505616472⟩, ⟨false, 1442441348103⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 4546788862⟩, ⟨false, 1559133125⟩, ⟨false, 537194410⟩, ⟨false, 185931170⟩, ⟨false, 64631766⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 60291448433⟩, ⟨false, 27387693261⟩, ⟨false, 12723202434⟩, ⟨false, 6045764787⟩, ⟨false, 2936934248⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9858548813226387⟩, ⟨false, 9310348174678225⟩, ⟨false, 8826846233939867⟩, ⟨false, 8397584336827077⟩, ⟨false, 8013944699778239⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_38B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ ⟨972196751, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2371786374588158637⟩ ⟨18433, 20000⟩ ⟨1, 1⟩ supOwnB0_38B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_38B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_38B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_38B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_38B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_38B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_38B0.lowPanels) (congrArg₂ List.append supOwnB0_38B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 92565085922502866⟩, ⟨false, 92565085922502866⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_38B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_38B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_38B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_38B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_38B0.highPanels) (congrArg₂ List.append supOwnB0_38B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ supOwnB0_38B0.c ⟨⟨false, 2371786374588158637⟩, ⟨false, 2371786374588158637⟩⟩ ⟨⟨false, 1600913860682650374⟩, ⟨false, 1600913860682650374⟩⟩ ⟨⟨false, 7431811357150613⟩, ⟨false, 7431811357150613⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_38B0.highPanels)) = [])))))))))
    supOwnB0_38B0_fin

private theorem supOwnB0_38G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨27, 25⟩ ⟨217, 200⟩ ⟨3, 1⟩ ⟨972196751, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2371786374588158637⟩ supOwnB0_38G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_38G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_38B0] at hsc
  cases hsc with
  | head => exact supOwnB0_38B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_38Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_38Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_38_head supOwnB0_38_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_38G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_38G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_39_dbase :
    computeStripDBaseHi supOwnB0_39Strip.rhoLo supOwnB0_39Strip.rhoHi supOwnB0_39Strip.R
      supOwnB0_39Strip.bRhoHiHi supOwnB0_39Strip.bRhoLoHi supOwnB0_39Strip.sRhoLo = some ⟨false, 2375703069147315476⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_39Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_39G0_head :
    checkSupportHGroupHeader ⟨109, 100⟩ supOwnB0_39G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_39B0_bds :
    computeSubcellBounds ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ ⟨485296971, 500000000⟩ ⟨false, 2375703069147315476⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ supOwnB0_39B0 =
      some (⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩, ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩, ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩, ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_39B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70270116305589⟩, ⟨false, 26922934901385721⟩), (⟨false, 74822242057295⟩, ⟨false, 26895479030130051⟩), (⟨false, 79358108910631⟩, ⟨false, 26868071313314288⟩), (⟨false, 83877770715228⟩, ⟨false, 26840711651531366⟩), (⟨false, 88381281144835⟩, ⟨false, 26813399945595234⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_39B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5005978700587081⟩, ⟨false, 71051494892337873⟩), (⟨false, 5129063028777252⟩, ⟨false, 69351699169401412⟩), (⟨false, 5236824430837258⟩, ⟨false, 67716493202414355⟩), (⟨false, 5330553875014472⟩, ⟨false, 66142864298708651⟩), (⟨false, 5411463790295240⟩, ⟨false, 64627820488045721⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_39B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3986369605507817⟩, ⟨false, 10970213446367635⟩), (⟨false, 3792245025758211⟩, ⟨false, 9866675145805611⟩), (⟨false, 3595787441282307⟩, ⟨false, 8878905893198772⟩), (⟨false, 3399872705453112⟩, ⟨false, 7994246461656374⟩), (⟨false, 3206733351062919⟩, ⟨false, 7201477076150988⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_39B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1850883387853254⟩, ⟨false, 2354656356083646⟩), (⟨false, 1592564394589950⟩, ⟨false, 1926163293723454⟩), (⟨false, 1366585803653665⟩, ⟨false, 1577128279802553⟩), (⟨false, 1169995196865212⟩, ⟨false, 1292527219318846⟩), (⟨false, 999750862911331⟩, ⟨false, 1060233301936757⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_39B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 462829105261032⟩, ⟨false, 314472891415776⟩), (⟨false, 349379830186528⟩, ⟨false, 226880612878071⟩), (⟨false, 263078643688558⟩, ⟨false, 163912709000205⟩), (⟨false, 197605699083992⟩, ⟨false, 118579255003646⟩), (⟨false, 148143493020863⟩, ⟨false, 85894530905780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_39B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12988484026054⟩, ⟨false, 7527439728677⟩, ⟨false, 4376663134437⟩, ⟨false, 2552149539899⟩, ⟨false, 1492163927749⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_39B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 5698193872⟩, ⟨false, 1971738738⟩, ⟨false, 685243239⟩, ⟨false, 239142574⟩, ⟨false, 83794517⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_39B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 71197460278⟩, ⟨false, 32501527249⟩, ⟨false, 15157319897⟩, ⟨false, 7223952095⟩, ⟨false, 3517640272⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c
      ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_39B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10125078747252590⟩, ⟨false, 9563835302764882⟩, ⟨false, 9069102765440562⟩, ⟨false, 8629812502437635⟩, ⟨false, 8237658404527866⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_39B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ ⟨485296971, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ supOwnB0_39B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 70270116305589⟩, ⟨false, 26922934901385721⟩), (⟨false, 74822242057295⟩, ⟨false, 26895479030130051⟩), (⟨false, 79358108910631⟩, ⟨false, 26868071313314288⟩), (⟨false, 83877770715228⟩, ⟨false, 26840711651531366⟩), (⟨false, 88381281144835⟩, ⟨false, 26813399945595234⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5005978700587081⟩, ⟨false, 71051494892337873⟩), (⟨false, 5129063028777252⟩, ⟨false, 69351699169401412⟩), (⟨false, 5236824430837258⟩, ⟨false, 67716493202414355⟩), (⟨false, 5330553875014472⟩, ⟨false, 66142864298708651⟩), (⟨false, 5411463790295240⟩, ⟨false, 64627820488045721⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 3986369605507817⟩, ⟨false, 10970213446367635⟩), (⟨false, 3792245025758211⟩, ⟨false, 9866675145805611⟩), (⟨false, 3595787441282307⟩, ⟨false, 8878905893198772⟩), (⟨false, 3399872705453112⟩, ⟨false, 7994246461656374⟩), (⟨false, 3206733351062919⟩, ⟨false, 7201477076150988⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1850883387853254⟩, ⟨false, 2354656356083646⟩), (⟨false, 1592564394589950⟩, ⟨false, 1926163293723454⟩), (⟨false, 1366585803653665⟩, ⟨false, 1577128279802553⟩), (⟨false, 1169995196865212⟩, ⟨false, 1292527219318846⟩), (⟨false, 999750862911331⟩, ⟨false, 1060233301936757⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 462829105261032⟩, ⟨false, 314472891415776⟩), (⟨false, 349379830186528⟩, ⟨false, 226880612878071⟩), (⟨false, 263078643688558⟩, ⟨false, 163912709000205⟩), (⟨false, 197605699083992⟩, ⟨false, 118579255003646⟩), (⟨false, 148143493020863⟩, ⟨false, 85894530905780⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 12988484026054⟩, ⟨false, 7527439728677⟩, ⟨false, 4376663134437⟩, ⟨false, 2552149539899⟩, ⟨false, 1492163927749⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 5698193872⟩, ⟨false, 1971738738⟩, ⟨false, 685243239⟩, ⟨false, 239142574⟩, ⟨false, 83794517⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 71197460278⟩, ⟨false, 32501527249⟩, ⟨false, 15157319897⟩, ⟨false, 7223952095⟩, ⟨false, 3517640272⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 10125078747252590⟩, ⟨false, 9563835302764882⟩, ⟨false, 9069102765440562⟩, ⟨false, 8629812502437635⟩, ⟨false, 8237658404527866⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_39B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ ⟨485296971, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2375703069147315476⟩ ⟨91743, 100000⟩ ⟨1, 1⟩ supOwnB0_39B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_39B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_39B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_39B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_39B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_39B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_39B0.lowPanels) (congrArg₂ List.append supOwnB0_39B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 95314259753028176⟩, ⟨false, 95314259753028176⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_39B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_39B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_39B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_39B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_39B0.highPanels) (congrArg₂ List.append supOwnB0_39B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ supOwnB0_39B0.c ⟨⟨false, 2375703069147315476⟩, ⟨false, 2375703069147315476⟩⟩ ⟨⟨false, 1627266352216521163⟩, ⟨false, 1627266352216521163⟩⟩ ⟨⟨false, 7879814953547683⟩, ⟨false, 7879814953547683⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_39B0.highPanels)) = [])))))))))
    supOwnB0_39B0_fin

private theorem supOwnB0_39G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨217, 200⟩ ⟨109, 100⟩ ⟨3, 1⟩ ⟨485296971, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2375703069147315476⟩ supOwnB0_39G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_39G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_39B0] at hsc
  cases hsc with
  | head => exact supOwnB0_39B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_39Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_39Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_39_head supOwnB0_39_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_39G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_39G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
