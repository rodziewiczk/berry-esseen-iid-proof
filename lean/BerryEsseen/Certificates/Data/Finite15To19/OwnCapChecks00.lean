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

private theorem supOwnB0_00_dbase :
    computeStripDBaseHi supOwnB0_00Strip.rhoLo supOwnB0_00Strip.rhoHi supOwnB0_00Strip.R
      supOwnB0_00Strip.bRhoHiHi supOwnB0_00Strip.bRhoLoHi supOwnB0_00Strip.sRhoLo = some ⟨false, 2309688215722036140⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_00Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00G0_head :
    checkSupportHGroupHeader ⟨201, 200⟩ supOwnB0_00G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00B0_bds :
    computeSubcellBounds ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ ⟨62395949, 62500000⟩ ⟨false, 2309688215722036140⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ supOwnB0_00B0 =
      some (⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩, ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩, ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩, ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_00B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 17561667713879⟩, ⟨false, 26912232521765866⟩), (⟨false, 18697848052342⟩, ⟨false, 26884083442293754⟩), (⟨false, 19829791053217⟩, ⟨false, 26855985007660117⟩), (⟨false, 20957510579056⟩, ⟨false, 26827937110611645⟩), (⟨false, 22081046850810⟩, ⟨false, 26799939644139670⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_00B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1793795716815899⟩, ⟨false, 70381384655170718⟩), (⟨false, 1831200624271076⟩, ⟨false, 68664485882957319⟩), (⟨false, 1862878306779540⟩, ⟨false, 67014266259907102⟩), (⟨false, 1889362224701023⟩, ⟨false, 65427439217422551⟩), (⟨false, 1911123198394353⟩, ⟨false, 63900906410784173⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_00B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 1864611138279217⟩, ⟨false, 10525642022199264⟩), (⟨false, 1766105891711512⟩, ⟨false, 9442892263282942⟩), (⟨false, 1667419326166873⟩, ⟨false, 8476276500933872⟩), (⟨false, 1569874325424499⟩, ⟨false, 7612812163137803⟩), (⟨false, 1474475016642268⟩, ⟨false, 6841025852768924⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_00B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 979217423675390⟩, ⟨false, 2177169850695853⟩), (⟨false, 837509644833533⟩, ⟨false, 1772400886357861⟩), (⟨false, 714455131452977⟩, ⟨false, 1444299509146235⟩), (⟨false, 608159688202963⟩, ⟨false, 1178061106258059⟩), (⟨false, 516736179785182⟩, ⟨false, 961796316816332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_00B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 235687460814245⟩, ⟨false, 276867179486152⟩), (⟨false, 175455412137900⟩, ⟨false, 198177233341693⟩), (⟨false, 130385440256067⟩, ⟨false, 142056102232334⟩), (⟨false, 96756950233085⟩, ⟨false, 101968977019583⟩), (⟨false, 71722170973851⟩, ⟨false, 73292001829651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_00B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6081496916207⟩, ⟨false, 3386569620349⟩, ⟨false, 1891919785862⟩, ⟨false, 1059986666185⟩, ⟨false, 595437013172⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_00B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 61434852⟩, ⟨false, 17167606⟩, ⟨false, 4818795⟩, ⟨false, 1358217⟩, ⟨false, 384323⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_00B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 3491759817⟩, ⟨false, 1297019010⟩, ⟨false, 483729379⟩, ⟨false, 181072936⟩, ⟨false, 68009113⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c
      ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_00B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7752746742199898⟩, ⟨false, 7297940882919445⟩, ⟨false, 6895076101189578⟩, ⟨false, 6535761284074602⟩, ⟨false, 6213318986297621⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_00B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ ⟨62395949, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ supOwnB0_00B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 17561667713879⟩, ⟨false, 26912232521765866⟩), (⟨false, 18697848052342⟩, ⟨false, 26884083442293754⟩), (⟨false, 19829791053217⟩, ⟨false, 26855985007660117⟩), (⟨false, 20957510579056⟩, ⟨false, 26827937110611645⟩), (⟨false, 22081046850810⟩, ⟨false, 26799939644139670⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1793795716815899⟩, ⟨false, 70381384655170718⟩), (⟨false, 1831200624271076⟩, ⟨false, 68664485882957319⟩), (⟨false, 1862878306779540⟩, ⟨false, 67014266259907102⟩), (⟨false, 1889362224701023⟩, ⟨false, 65427439217422551⟩), (⟨false, 1911123198394353⟩, ⟨false, 63900906410784173⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 1864611138279217⟩, ⟨false, 10525642022199264⟩), (⟨false, 1766105891711512⟩, ⟨false, 9442892263282942⟩), (⟨false, 1667419326166873⟩, ⟨false, 8476276500933872⟩), (⟨false, 1569874325424499⟩, ⟨false, 7612812163137803⟩), (⟨false, 1474475016642268⟩, ⟨false, 6841025852768924⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 979217423675390⟩, ⟨false, 2177169850695853⟩), (⟨false, 837509644833533⟩, ⟨false, 1772400886357861⟩), (⟨false, 714455131452977⟩, ⟨false, 1444299509146235⟩), (⟨false, 608159688202963⟩, ⟨false, 1178061106258059⟩), (⟨false, 516736179785182⟩, ⟨false, 961796316816332⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 235687460814245⟩, ⟨false, 276867179486152⟩), (⟨false, 175455412137900⟩, ⟨false, 198177233341693⟩), (⟨false, 130385440256067⟩, ⟨false, 142056102232334⟩), (⟨false, 96756950233085⟩, ⟨false, 101968977019583⟩), (⟨false, 71722170973851⟩, ⟨false, 73292001829651⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6081496916207⟩, ⟨false, 3386569620349⟩, ⟨false, 1891919785862⟩, ⟨false, 1059986666185⟩, ⟨false, 595437013172⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 61434852⟩, ⟨false, 17167606⟩, ⟨false, 4818795⟩, ⟨false, 1358217⟩, ⟨false, 384323⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 3491759817⟩, ⟨false, 1297019010⟩, ⟨false, 483729379⟩, ⟨false, 181072936⟩, ⟨false, 68009113⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7752746742199898⟩, ⟨false, 7297940882919445⟩, ⟨false, 6895076101189578⟩, ⟨false, 6535761284074602⟩, ⟨false, 6213318986297621⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_00B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ ⟨62395949, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2309688215722036140⟩ ⟨49751, 50000⟩ ⟨1, 1⟩ supOwnB0_00B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_00B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_00B0.lowPanels) (congrArg₂ List.append supOwnB0_00B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 22203394774926294⟩, ⟨false, 22203394774926294⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_00B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_00B0.highPanels) (congrArg₂ List.append supOwnB0_00B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ supOwnB0_00B0.c ⟨⟨false, 2309688215722036140⟩, ⟨false, 2309688215722036140⟩⟩ ⟨⟨false, 1179273996140717765⟩, ⟨false, 1179273996140717765⟩⟩ ⟨⟨false, 427601304651991⟩, ⟨false, 427601304651991⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_00B0.highPanels)) = [])))))))))
    supOwnB0_00B0_fin

private theorem supOwnB0_00G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨1, 1⟩ ⟨201, 200⟩ ⟨3, 1⟩ ⟨62395949, 62500000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2309688215722036140⟩ supOwnB0_00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_00G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_00B0] at hsc
  cases hsc with
  | head => exact supOwnB0_00B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_00Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_00Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_00_head supOwnB0_00_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_00G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_00G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_01_dbase :
    computeStripDBaseHi supOwnB0_01Strip.rhoLo supOwnB0_01Strip.rhoHi supOwnB0_01Strip.R
      supOwnB0_01Strip.bRhoHiHi supOwnB0_01Strip.bRhoLoHi supOwnB0_01Strip.sRhoLo = some ⟨false, 2311612417501873371⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_01Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01G0_head :
    checkSupportHGroupHeader ⟨403, 400⟩ supOwnB0_01G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01B0_bds :
    computeSubcellBounds ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ ⟨997504163, 1000000000⟩ ⟨false, 2311612417501873371⟩ ⟨19851, 20000⟩ ⟨1, 1⟩ supOwnB0_01B0 =
      some (⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩, ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩, ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩, ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_01B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 21272628237857⟩, ⟨false, 26912232521765866⟩), (⟨false, 22649079967561⟩, ⟨false, 26884083442293754⟩), (⟨false, 24020419513507⟩, ⟨false, 26855985007660117⟩), (⟨false, 25386871858560⟩, ⟨false, 26827937110611645⟩), (⟨false, 26748372460877⟩, ⟨false, 26799939644139670⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_01B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1974874666652641⟩, ⟨false, 70381384655170718⟩), (⟨false, 2017159788890479⟩, ⟨false, 68664485882957319⟩), (⟨false, 2053188101442829⟩, ⟨false, 67014266259907102⟩), (⟨false, 2083531614371523⟩, ⟨false, 65427439217422551⟩), (⟨false, 2108708125274132⟩, ⟨false, 63900906410784173⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_01B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 1959653337119992⟩, ⟨false, 10525642022199264⟩), (⟨false, 1856470010623022⟩, ⟨false, 9442892263282942⟩), (⟨false, 1753056635890587⟩, ⟨false, 8476276500933872⟩), (⟨false, 1650804128755571⟩, ⟨false, 7612812163137803⟩), (⟨false, 1550769198119923⟩, ⟨false, 6841025852768924⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_01B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1011652486666221⟩, ⟨false, 2177169850695853⟩), (⟨false, 865335903652843⟩, ⟨false, 1772400886357861⟩), (⟨false, 738262971862545⟩, ⟨false, 1444299509146235⟩), (⟨false, 628483000957759⟩, ⟨false, 1178061106258059⟩), (⟨false, 534051500360209⟩, ⟨false, 961796316816332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_01B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 242009475069176⟩, ⟨false, 276867179486152⟩), (⟨false, 180197610020939⟩, ⟨false, 198177233341693⟩), (⟨false, 133935214954122⟩, ⟨false, 142056102232334⟩), (⟨false, 99409635727003⟩, ⟨false, 101968977019583⟩), (⟨false, 73701735867106⟩, ⟨false, 73292001829651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_01B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6173846243104⟩, ⟨false, 3440601875494⟩, ⟨false, 1923565223316⟩, ⟨false, 1078536707062⟩, ⟨false, 606318903343⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_01B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 70252283⟩, ⟨false, 19770297⟩, ⟨false, 5588446⟩, ⟨false, 1586211⟩, ⟨false, 451975⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_01B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 5681038312⟩, ⟨false, 2413039465⟩, ⟨false, 1060229638⟩, ⟨false, 481044939⟩, ⟨false, 224583443⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c
      ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_01B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7853773496495042⟩, ⟨false, 7395634958990918⟩, ⟨false, 6989842888745692⟩, ⟨false, 6627863723756257⟩, ⟨false, 6302982610354438⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_01B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ ⟨997504163, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19851, 20000⟩ ⟨1, 1⟩ supOwnB0_01B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 21272628237857⟩, ⟨false, 26912232521765866⟩), (⟨false, 22649079967561⟩, ⟨false, 26884083442293754⟩), (⟨false, 24020419513507⟩, ⟨false, 26855985007660117⟩), (⟨false, 25386871858560⟩, ⟨false, 26827937110611645⟩), (⟨false, 26748372460877⟩, ⟨false, 26799939644139670⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 1974874666652641⟩, ⟨false, 70381384655170718⟩), (⟨false, 2017159788890479⟩, ⟨false, 68664485882957319⟩), (⟨false, 2053188101442829⟩, ⟨false, 67014266259907102⟩), (⟨false, 2083531614371523⟩, ⟨false, 65427439217422551⟩), (⟨false, 2108708125274132⟩, ⟨false, 63900906410784173⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 1959653337119992⟩, ⟨false, 10525642022199264⟩), (⟨false, 1856470010623022⟩, ⟨false, 9442892263282942⟩), (⟨false, 1753056635890587⟩, ⟨false, 8476276500933872⟩), (⟨false, 1650804128755571⟩, ⟨false, 7612812163137803⟩), (⟨false, 1550769198119923⟩, ⟨false, 6841025852768924⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1011652486666221⟩, ⟨false, 2177169850695853⟩), (⟨false, 865335903652843⟩, ⟨false, 1772400886357861⟩), (⟨false, 738262971862545⟩, ⟨false, 1444299509146235⟩), (⟨false, 628483000957759⟩, ⟨false, 1178061106258059⟩), (⟨false, 534051500360209⟩, ⟨false, 961796316816332⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 242009475069176⟩, ⟨false, 276867179486152⟩), (⟨false, 180197610020939⟩, ⟨false, 198177233341693⟩), (⟨false, 133935214954122⟩, ⟨false, 142056102232334⟩), (⟨false, 99409635727003⟩, ⟨false, 101968977019583⟩), (⟨false, 73701735867106⟩, ⟨false, 73292001829651⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6173846243104⟩, ⟨false, 3440601875494⟩, ⟨false, 1923565223316⟩, ⟨false, 1078536707062⟩, ⟨false, 606318903343⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 70252283⟩, ⟨false, 19770297⟩, ⟨false, 5588446⟩, ⟨false, 1586211⟩, ⟨false, 451975⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 5681038312⟩, ⟨false, 2413039465⟩, ⟨false, 1060229638⟩, ⟨false, 481044939⟩, ⟨false, 224583443⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7853773496495042⟩, ⟨false, 7395634958990918⟩, ⟨false, 6989842888745692⟩, ⟨false, 6627863723756257⟩, ⟨false, 6302982610354438⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_01B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ ⟨997504163, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2311612417501873371⟩ ⟨19851, 20000⟩ ⟨1, 1⟩ supOwnB0_01B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_01B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_01B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_01B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_01B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_01B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_01B0.lowPanels) (congrArg₂ List.append supOwnB0_01B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 27202931729277885⟩, ⟨false, 27202931729277885⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_01B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_01B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_01B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_01B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_01B0.highPanels) (congrArg₂ List.append supOwnB0_01B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ supOwnB0_01B0.c ⟨⟨false, 2311612417501873371⟩, ⟨false, 2311612417501873371⟩⟩ ⟨⟨false, 1192450241907653162⟩, ⟨false, 1192450241907653162⟩⟩ ⟨⟨false, 641847247805563⟩, ⟨false, 641847247805563⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_01B0.highPanels)) = [])))))))))
    supOwnB0_01B0_fin

private theorem supOwnB0_01G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨201, 200⟩ ⟨403, 400⟩ ⟨3, 1⟩ ⟨997504163, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2311612417501873371⟩ supOwnB0_01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_01G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_01B0] at hsc
  cases hsc with
  | head => exact supOwnB0_01B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_01Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_01Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_01_head supOwnB0_01_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_01G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_01G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_02_dbase :
    computeStripDBaseHi supOwnB0_02Strip.rhoLo supOwnB0_02Strip.rhoHi supOwnB0_02Strip.R
      supOwnB0_02Strip.bRhoHiHi supOwnB0_02Strip.bRhoLoHi supOwnB0_02Strip.sRhoLo = some ⟨false, 2313537683428259354⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_02Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02G0_head :
    checkSupportHGroupHeader ⟨101, 100⟩ supOwnB0_02G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02B0_bds :
    computeSubcellBounds ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ ⟨199334813, 200000000⟩ ⟨false, 2313537683428259354⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ supOwnB0_02B0 =
      some (⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩, ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩, ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩, ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_02B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 24432494216085⟩, ⟨false, 26912232521765866⟩), (⟨false, 26013940717553⟩, ⟨false, 26884083442293754⟩), (⟨false, 27589577648460⟩, ⟨false, 26855985007660117⟩), (⟨false, 29159424527569⟩, ⟨false, 26827937110611645⟩), (⟨false, 30723501015818⟩, ⟨false, 26799939644139670⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_02B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2139815695293969⟩, ⟨false, 70381384655170718⟩), (⟨false, 2186456510292323⟩, ⟨false, 68664485882957319⟩), (⟨false, 2226352814593150⟩, ⟨false, 67014266259907102⟩), (⟨false, 2260113943199088⟩, ⟨false, 65427439217422551⟩), (⟨false, 2288297651542574⟩, ⟨false, 63900906410784173⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_02B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2050328387235729⟩, ⟨false, 10525642022199264⟩), (⟨false, 1942666644988724⟩, ⟨false, 9442892263282942⟩), (⟨false, 1834729984144149⟩, ⟨false, 8476276500933872⟩), (⟨false, 1727974256857596⟩, ⟨false, 7612812163137803⟩), (⟨false, 1623506335493623⟩, ⟨false, 6841025852768924⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_02B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1043111003605719⟩, ⟨false, 2177169850695853⟩), (⟨false, 892319732912804⟩, ⟨false, 1772400886357861⟩), (⟨false, 761345987579437⟩, ⟨false, 1444299509146235⟩), (⟨false, 648184060322284⟩, ⟨false, 1178061106258059⟩), (⟨false, 550833631500892⟩, ⟨false, 961796316816332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_02B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 248236905149392⟩, ⟨false, 276867179486152⟩), (⟨false, 184870156800809⟩, ⟨false, 198177233341693⟩), (⟨false, 137433786505393⟩, ⟨false, 142056102232334⟩), (⟨false, 102024731420543⟩, ⟨false, 101968977019583⟩), (⟨false, 75653735421201⟩, ⟨false, 73292001829651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_02B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6267593880556⟩, ⟨false, 3495490837469⟩, ⟨false, 1955735294467⟩, ⟨false, 1097407836846⟩, ⟨false, 617397177154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_02B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 80223274⟩, ⟨false, 22733740⟩, ⟨false, 6470821⟩, ⟨false, 1849399⟩, ⟨false, 530608⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_02B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 7310486627⟩, ⟨false, 3243570715⟩, ⟨false, 1487549382⟩, ⟨false, 701825862⟩, ⟨false, 338751298⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c
      ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_02B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7955587166456836⟩, ⟨false, 7494088578096055⟩, ⟨false, 7085367976572669⟩, ⟨false, 6720724927543628⟩, ⟨false, 6393406446995966⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_02B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ ⟨199334813, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ supOwnB0_02B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 24432494216085⟩, ⟨false, 26912232521765866⟩), (⟨false, 26013940717553⟩, ⟨false, 26884083442293754⟩), (⟨false, 27589577648460⟩, ⟨false, 26855985007660117⟩), (⟨false, 29159424527569⟩, ⟨false, 26827937110611645⟩), (⟨false, 30723501015818⟩, ⟨false, 26799939644139670⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2139815695293969⟩, ⟨false, 70381384655170718⟩), (⟨false, 2186456510292323⟩, ⟨false, 68664485882957319⟩), (⟨false, 2226352814593150⟩, ⟨false, 67014266259907102⟩), (⟨false, 2260113943199088⟩, ⟨false, 65427439217422551⟩), (⟨false, 2288297651542574⟩, ⟨false, 63900906410784173⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2050328387235729⟩, ⟨false, 10525642022199264⟩), (⟨false, 1942666644988724⟩, ⟨false, 9442892263282942⟩), (⟨false, 1834729984144149⟩, ⟨false, 8476276500933872⟩), (⟨false, 1727974256857596⟩, ⟨false, 7612812163137803⟩), (⟨false, 1623506335493623⟩, ⟨false, 6841025852768924⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1043111003605719⟩, ⟨false, 2177169850695853⟩), (⟨false, 892319732912804⟩, ⟨false, 1772400886357861⟩), (⟨false, 761345987579437⟩, ⟨false, 1444299509146235⟩), (⟨false, 648184060322284⟩, ⟨false, 1178061106258059⟩), (⟨false, 550833631500892⟩, ⟨false, 961796316816332⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 248236905149392⟩, ⟨false, 276867179486152⟩), (⟨false, 184870156800809⟩, ⟨false, 198177233341693⟩), (⟨false, 137433786505393⟩, ⟨false, 142056102232334⟩), (⟨false, 102024731420543⟩, ⟨false, 101968977019583⟩), (⟨false, 75653735421201⟩, ⟨false, 73292001829651⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6267593880556⟩, ⟨false, 3495490837469⟩, ⟨false, 1955735294467⟩, ⟨false, 1097407836846⟩, ⟨false, 617397177154⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 80223274⟩, ⟨false, 22733740⟩, ⟨false, 6470821⟩, ⟨false, 1849399⟩, ⟨false, 530608⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 7310486627⟩, ⟨false, 3243570715⟩, ⟨false, 1487549382⟩, ⟨false, 701825862⟩, ⟨false, 338751298⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7955587166456836⟩, ⟨false, 7494088578096055⟩, ⟨false, 7085367976572669⟩, ⟨false, 6720724927543628⟩, ⟨false, 6393406446995966⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_02B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ ⟨199334813, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2313537683428259354⟩ ⟨99009, 100000⟩ ⟨1, 1⟩ supOwnB0_02B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_02B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_02B0.lowPanels) (congrArg₂ List.append supOwnB0_02B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 31422139590214064⟩, ⟨false, 31422139590214064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_02B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_02B0.highPanels) (congrArg₂ List.append supOwnB0_02B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ supOwnB0_02B0.c ⟨⟨false, 2313537683428259354⟩, ⟨false, 2313537683428259354⟩⟩ ⟨⟨false, 1205626487674588554⟩, ⟨false, 1205626487674588554⟩⟩ ⟨⟨false, 856390354834773⟩, ⟨false, 856390354834773⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_02B0.highPanels)) = [])))))))))
    supOwnB0_02B0_fin

private theorem supOwnB0_02G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨403, 400⟩ ⟨101, 100⟩ ⟨3, 1⟩ ⟨199334813, 200000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2313537683428259354⟩ supOwnB0_02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_02G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_02B0] at hsc
  cases hsc with
  | head => exact supOwnB0_02B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_02Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_02Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_02_head supOwnB0_02_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_02G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_02G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_03_dbase :
    computeStripDBaseHi supOwnB0_03Strip.rhoLo supOwnB0_03Strip.rhoHi supOwnB0_03Strip.R
      supOwnB0_03Strip.bRhoHiHi supOwnB0_03Strip.bRhoLoHi supOwnB0_03Strip.sRhoLo = some ⟨false, 2315464014654115594⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_03Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03G0_head :
    checkSupportHGroupHeader ⟨81, 80⟩ supOwnB0_03G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03B0_bds :
    computeSubcellBounds ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ ⟨995844891, 1000000000⟩ ⟨false, 2315464014654115594⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ supOwnB0_03B0 =
      some (⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩, ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩, ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩, ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_03B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 27232594976130⟩, ⟨false, 26912232521765866⟩), (⟨false, 28995311400239⟩, ⟨false, 26884083442293754⟩), (⟨false, 30751555544243⟩, ⟨false, 26855985007660117⟩), (⟨false, 32501349389163⟩, ⟨false, 26827937110611645⟩), (⟨false, 34244714842440⟩, ⟨false, 26799939644139670⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_03B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2292381884780377⟩, ⟨false, 70381384655170718⟩), (⟨false, 2342992143744979⟩, ⟨false, 68664485882957319⟩), (⟨false, 2386404606060515⟩, ⟨false, 67014266259907102⟩), (⟨false, 2423264468411387⟩, ⟨false, 65427439217422551⟩), (⟨false, 2454167500781818⟩, ⟨false, 63900906410784173⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_03B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2137210943368429⟩, ⟨false, 10525642022199264⟩), (⟨false, 2025245737726611⟩, ⟨false, 9442892263282942⟩), (⟨false, 1912963929244973⟩, ⟨false, 8476276500933872⟩), (⟨false, 1801883644100244⟩, ⟨false, 7612812163137803⟩), (⟨false, 1693159763727620⟩, ⟨false, 6841025852768924⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_03B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1073680365175834⟩, ⟨false, 2177169850695853⟩), (⟨false, 918536688526411⟩, ⟨false, 1772400886357861⟩), (⟨false, 783769322554538⟩, ⟨false, 1444299509146235⟩), (⟨false, 667318901528379⟩, ⟨false, 1178061106258059⟩), (⟨false, 567130676796277⟩, ⟨false, 961796316816332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_03B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 254377401487280⟩, ⟨false, 276867179486152⟩), (⟨false, 189478777172791⟩, ⟨false, 198177233341693⟩), (⟨false, 140885430660020⟩, ⟨false, 142056102232334⟩), (⟨false, 104605426032706⟩, ⟨false, 101968977019583⟩), (⟨false, 77580544754541⟩, ⟨false, 73292001829651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_03B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6362761707659⟩, ⟨false, 3551250416357⟩, ⟨false, 1988438839664⟩, ⟨false, 1116605670201⟩, ⟨false, 628675397293⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_03B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 91486464⟩, ⟨false, 26103861⟩, ⟨false, 7481100⟩, ⟨false, 2152785⟩, ⟨false, 621869⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_03B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8655026405⟩, ⟨false, 3922161092⟩, ⟨false, 1832742405⟩, ⟨false, 878073940⟩, ⟨false, 428840343⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c
      ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_03B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8058167390788688⟩, ⟨false, 7593302615202655⟩, ⟨false, 7181650946840876⟩, ⟨false, 6814343661757189⟩, ⟨false, 6484588747566544⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_03B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ ⟨995844891, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ supOwnB0_03B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 27232594976130⟩, ⟨false, 26912232521765866⟩), (⟨false, 28995311400239⟩, ⟨false, 26884083442293754⟩), (⟨false, 30751555544243⟩, ⟨false, 26855985007660117⟩), (⟨false, 32501349389163⟩, ⟨false, 26827937110611645⟩), (⟨false, 34244714842440⟩, ⟨false, 26799939644139670⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2292381884780377⟩, ⟨false, 70381384655170718⟩), (⟨false, 2342992143744979⟩, ⟨false, 68664485882957319⟩), (⟨false, 2386404606060515⟩, ⟨false, 67014266259907102⟩), (⟨false, 2423264468411387⟩, ⟨false, 65427439217422551⟩), (⟨false, 2454167500781818⟩, ⟨false, 63900906410784173⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2137210943368429⟩, ⟨false, 10525642022199264⟩), (⟨false, 2025245737726611⟩, ⟨false, 9442892263282942⟩), (⟨false, 1912963929244973⟩, ⟨false, 8476276500933872⟩), (⟨false, 1801883644100244⟩, ⟨false, 7612812163137803⟩), (⟨false, 1693159763727620⟩, ⟨false, 6841025852768924⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1073680365175834⟩, ⟨false, 2177169850695853⟩), (⟨false, 918536688526411⟩, ⟨false, 1772400886357861⟩), (⟨false, 783769322554538⟩, ⟨false, 1444299509146235⟩), (⟨false, 667318901528379⟩, ⟨false, 1178061106258059⟩), (⟨false, 567130676796277⟩, ⟨false, 961796316816332⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 254377401487280⟩, ⟨false, 276867179486152⟩), (⟨false, 189478777172791⟩, ⟨false, 198177233341693⟩), (⟨false, 140885430660020⟩, ⟨false, 142056102232334⟩), (⟨false, 104605426032706⟩, ⟨false, 101968977019583⟩), (⟨false, 77580544754541⟩, ⟨false, 73292001829651⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6362761707659⟩, ⟨false, 3551250416357⟩, ⟨false, 1988438839664⟩, ⟨false, 1116605670201⟩, ⟨false, 628675397293⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 91486464⟩, ⟨false, 26103861⟩, ⟨false, 7481100⟩, ⟨false, 2152785⟩, ⟨false, 621869⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8655026405⟩, ⟨false, 3922161092⟩, ⟨false, 1832742405⟩, ⟨false, 878073940⟩, ⟨false, 428840343⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8058167390788688⟩, ⟨false, 7593302615202655⟩, ⟨false, 7181650946840876⟩, ⟨false, 6814343661757189⟩, ⟨false, 6484588747566544⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_03B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ ⟨995844891, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2315464014654115594⟩ ⟨19753, 20000⟩ ⟨1, 1⟩ supOwnB0_03B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_03B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_03B0.lowPanels) (congrArg₂ List.append supOwnB0_03B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 35143205901106703⟩, ⟨false, 35143205901106703⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_03B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_03B0.highPanels) (congrArg₂ List.append supOwnB0_03B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ supOwnB0_03B0.c ⟨⟨false, 2315464014654115594⟩, ⟨false, 2315464014654115594⟩⟩ ⟨⟨false, 1218802733441523950⟩, ⟨false, 1218802733441523950⟩⟩ ⟨⟨false, 1071230709178886⟩, ⟨false, 1071230709178886⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_03B0.highPanels)) = [])))))))))
    supOwnB0_03B0_fin

private theorem supOwnB0_03G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨101, 100⟩ ⟨81, 80⟩ ⟨3, 1⟩ ⟨995844891, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2315464014654115594⟩ supOwnB0_03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_03G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_03B0] at hsc
  cases hsc with
  | head => exact supOwnB0_03B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_03Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_03Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_03_head supOwnB0_03_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_03G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_03G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_04_dbase :
    computeStripDBaseHi supOwnB0_04Strip.rhoLo supOwnB0_04Strip.rhoHi supOwnB0_04Strip.R
      supOwnB0_04Strip.bRhoHiHi supOwnB0_04Strip.bRhoLoHi supOwnB0_04Strip.sRhoLo = some ⟨false, 2317391407720677576⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_04Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04G0_head :
    checkSupportHGroupHeader ⟨203, 200⟩ supOwnB0_04G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04B0_bds :
    computeSubcellBounds ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ ⟨497508319, 500000000⟩ ⟨false, 2317391407720677576⟩ ⟨49261, 50000⟩ ⟨1, 1⟩ supOwnB0_04B0 =
      some (⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩, ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩, ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩, ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_04B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 29773808542148⟩, ⟨false, 26912232521765866⟩), (⟨false, 31701033022466⟩, ⟨false, 26884083442293754⟩), (⟨false, 33621183717379⟩, ⟨false, 26855985007660117⟩), (⟨false, 35534284653270⟩, ⟨false, 26827937110611645⟩), (⟨false, 37440359776054⟩, ⟨false, 26799939644139670⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_04B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2435057237940695⟩, ⟨false, 70381384655170718⟩), (⟨false, 2489341948018219⟩, ⟨false, 68664485882957319⟩), (⟨false, 2536001813767526⟩, ⟨false, 67014266259907102⟩), (⟨false, 2575718969764304⟩, ⟨false, 65427439217422551⟩), (⟨false, 2609123354759297⟩, ⟨false, 63900906410784173⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_04B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2220758966094304⟩, ⟨false, 10525642022199264⟩), (⟨false, 2104645230778359⟩, ⟨false, 9442892263282942⟩), (⟨false, 1988175956355368⟩, ⟨false, 8476276500933872⟩), (⟨false, 1872929108404330⟩, ⟨false, 7612812163137803⟩), (⟨false, 1760105706336836⟩, ⟨false, 6841025852768924⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_04B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1103435703788320⟩, ⟨false, 2177169850695853⟩), (⟨false, 944051700987091⟩, ⟨false, 1772400886357861⟩), (⟨false, 805588936775461⟩, ⟨false, 1444299509146235⟩), (⟨false, 685935640975810⟩, ⟨false, 1178061106258059⟩), (⟨false, 582983926063515⟩, ⟨false, 961796316816332⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_04B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 260437803853666⟩, ⟨false, 276867179486152⟩), (⟨false, 194028588172229⟩, ⟨false, 198177233341693⟩), (⟨false, 144293968602491⟩, ⟨false, 142056102232334⟩), (⟨false, 107154568811888⟩, ⟨false, 101968977019583⟩), (⟨false, 79484285821415⟩, ⟨false, 73292001829651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_04B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6459371706934⟩, ⟨false, 3607894630996⟩, ⟨false, 2021684791544⟩, ⟨false, 1136135892903⟩, ⟨false, 640157178355⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_04B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 104196481⟩, ⟨false, 29932097⟩, ⟨false, 8636369⟩, ⟨false, 2502034⟩, ⟨false, 727629⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_04B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9871419139⟩, ⟨false, 4525081853⟩, ⟨false, 2134318863⟩, ⟨false, 1029807268⟩, ⟨false, 505467473⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c
      ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_04B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8161518141994917⟩, ⟨false, 7693278618433795⟩, ⟨false, 7278691739004307⟩, ⟨false, 6908718827764983⟩, ⟨false, 6576527744808559⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_04B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ ⟨497508319, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨49261, 50000⟩ ⟨1, 1⟩ supOwnB0_04B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 29773808542148⟩, ⟨false, 26912232521765866⟩), (⟨false, 31701033022466⟩, ⟨false, 26884083442293754⟩), (⟨false, 33621183717379⟩, ⟨false, 26855985007660117⟩), (⟨false, 35534284653270⟩, ⟨false, 26827937110611645⟩), (⟨false, 37440359776054⟩, ⟨false, 26799939644139670⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2435057237940695⟩, ⟨false, 70381384655170718⟩), (⟨false, 2489341948018219⟩, ⟨false, 68664485882957319⟩), (⟨false, 2536001813767526⟩, ⟨false, 67014266259907102⟩), (⟨false, 2575718969764304⟩, ⟨false, 65427439217422551⟩), (⟨false, 2609123354759297⟩, ⟨false, 63900906410784173⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2220758966094304⟩, ⟨false, 10525642022199264⟩), (⟨false, 2104645230778359⟩, ⟨false, 9442892263282942⟩), (⟨false, 1988175956355368⟩, ⟨false, 8476276500933872⟩), (⟨false, 1872929108404330⟩, ⟨false, 7612812163137803⟩), (⟨false, 1760105706336836⟩, ⟨false, 6841025852768924⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1103435703788320⟩, ⟨false, 2177169850695853⟩), (⟨false, 944051700987091⟩, ⟨false, 1772400886357861⟩), (⟨false, 805588936775461⟩, ⟨false, 1444299509146235⟩), (⟨false, 685935640975810⟩, ⟨false, 1178061106258059⟩), (⟨false, 582983926063515⟩, ⟨false, 961796316816332⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 260437803853666⟩, ⟨false, 276867179486152⟩), (⟨false, 194028588172229⟩, ⟨false, 198177233341693⟩), (⟨false, 144293968602491⟩, ⟨false, 142056102232334⟩), (⟨false, 107154568811888⟩, ⟨false, 101968977019583⟩), (⟨false, 79484285821415⟩, ⟨false, 73292001829651⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 6459371706934⟩, ⟨false, 3607894630996⟩, ⟨false, 2021684791544⟩, ⟨false, 1136135892903⟩, ⟨false, 640157178355⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 104196481⟩, ⟨false, 29932097⟩, ⟨false, 8636369⟩, ⟨false, 2502034⟩, ⟨false, 727629⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9871419139⟩, ⟨false, 4525081853⟩, ⟨false, 2134318863⟩, ⟨false, 1029807268⟩, ⟨false, 505467473⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8161518141994917⟩, ⟨false, 7693278618433795⟩, ⟨false, 7278691739004307⟩, ⟨false, 6908718827764983⟩, ⟨false, 6576527744808559⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_04B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ ⟨497508319, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2317391407720677576⟩ ⟨49261, 50000⟩ ⟨1, 1⟩ supOwnB0_04B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_04B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_04B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_04B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_04B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_04B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_04B0.lowPanels) (congrArg₂ List.append supOwnB0_04B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 38510804699157300⟩, ⟨false, 38510804699157300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_04B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_04B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_04B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_04B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_04B0.highPanels) (congrArg₂ List.append supOwnB0_04B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ supOwnB0_04B0.c ⟨⟨false, 2317391407720677576⟩, ⟨false, 2317391407720677576⟩⟩ ⟨⟨false, 1231978979208459342⟩, ⟨false, 1231978979208459342⟩⟩ ⟨⟨false, 1286368649253685⟩, ⟨false, 1286368649253685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_04B0.highPanels)) = [])))))))))
    supOwnB0_04B0_fin

private theorem supOwnB0_04G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨81, 80⟩ ⟨203, 200⟩ ⟨3, 1⟩ ⟨497508319, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2317391407720677576⟩ supOwnB0_04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_04G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_04B0] at hsc
  cases hsc with
  | head => exact supOwnB0_04B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_04Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_04Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_04_head supOwnB0_04_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_04G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_04G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_05_dbase :
    computeStripDBaseHi supOwnB0_05Strip.rhoLo supOwnB0_05Strip.rhoHi supOwnB0_05Strip.R
      supOwnB0_05Strip.bRhoHiHi supOwnB0_05Strip.bRhoLoHi supOwnB0_05Strip.sRhoLo = some ⟨false, 2318355503741259914⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_05Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05G0_head :
    checkSupportHGroupHeader ⟨813, 800⟩ supOwnB0_05G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05B0_bds :
    computeSubcellBounds ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ ⟨497301429, 500000000⟩ ⟨false, 2318355503741259914⟩ ⟨123, 125⟩ ⟨1, 1⟩ supOwnB0_05B0 =
      some (⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩, ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩, ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩, ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_05B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 30384638653324⟩, ⟨false, 26917599947680929⟩), (⟨false, 32352153174050⟩, ⟨false, 26889798459318678⟩), (⟨false, 34312539194031⟩, ⟨false, 26862046359025857⟩), (⟨false, 36265820619178⟩, ⟨false, 26834343543533881⟩), (⟨false, 38212021276372⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_05B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2469528530258161⟩, ⟨false, 70716239943062666⟩), (⟨false, 2526002994478320⟩, ⟨false, 69007814704266279⟩), (⟨false, 2574768837906113⟩, ⟨false, 67365022860180456⟩), (⟨false, 2616508310068415⟩, ⟨false, 65784715968327254⟩), (⟨false, 2651845818344632⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_05B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2259872884805840⟩, ⟨false, 10746230700165314⟩), (⟨false, 2144835211807761⟩, ⟨false, 9653025967854169⟩), (⟨false, 2029059171610439⟩, ⟨false, 8675789566739682⟩), (⟨false, 1914161759810003⟩, ⟨false, 7801699150515526⟩), (⟨false, 1801383327490074⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_05B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1138831039878070⟩, ⟨false, 2264417837898393⟩), (⟨false, 976950795718240⟩, ⟨false, 1847892292696522⟩), (⟨false, 835874224019098⟩, ⟨false, 1509432522651866⟩), (⟨false, 713588451297507⟩, ⟨false, 1234120945007936⟩), (⟨false, 608058144474356⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_05B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 275815926606669⟩, ⟨false, 295123826533061⟩), (⟨false, 206404770859525⟩, ⟨false, 212083474774441⟩), (⟨false, 154176967264017⟩, ⟨false, 152623644229015⟩), (⟨false, 114995170200818⟩, ⟨false, 109983676500877⟩), (⟨false, 85670168033740⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_05B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7465793129146⟩, ⟨false, 4205388992225⟩, ⟨false, 2376443130451⟩, ⟨false, 1346794321066⟩, ⟨false, 765262105868⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_05B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 160946544⟩, ⟨false, 47455392⟩, ⟨false, 14052637⟩, ⟨false, 4177868⟩, ⟨false, 1246691⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_05B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 7632480033⟩, ⟨false, 3462360746⟩, ⟨false, 1615631579⟩, ⟨false, 770737096⟩, ⟨false, 373743970⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c
      ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_05B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7537263762219803⟩, ⟨false, 7085191989004518⟩, ⟨false, 6685024412621872⟩, ⟨false, 6328335113520177⟩, ⟨false, 6008428136767234⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_05B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ ⟨497301429, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨123, 125⟩ ⟨1, 1⟩ supOwnB0_05B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 30384638653324⟩, ⟨false, 26917599947680929⟩), (⟨false, 32352153174050⟩, ⟨false, 26889798459318678⟩), (⟨false, 34312539194031⟩, ⟨false, 26862046359025857⟩), (⟨false, 36265820619178⟩, ⟨false, 26834343543533881⟩), (⟨false, 38212021276372⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2469528530258161⟩, ⟨false, 70716239943062666⟩), (⟨false, 2526002994478320⟩, ⟨false, 69007814704266279⟩), (⟨false, 2574768837906113⟩, ⟨false, 67365022860180456⟩), (⟨false, 2616508310068415⟩, ⟨false, 65784715968327254⟩), (⟨false, 2651845818344632⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2259872884805840⟩, ⟨false, 10746230700165314⟩), (⟨false, 2144835211807761⟩, ⟨false, 9653025967854169⟩), (⟨false, 2029059171610439⟩, ⟨false, 8675789566739682⟩), (⟨false, 1914161759810003⟩, ⟨false, 7801699150515526⟩), (⟨false, 1801383327490074⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1138831039878070⟩, ⟨false, 2264417837898393⟩), (⟨false, 976950795718240⟩, ⟨false, 1847892292696522⟩), (⟨false, 835874224019098⟩, ⟨false, 1509432522651866⟩), (⟨false, 713588451297507⟩, ⟨false, 1234120945007936⟩), (⟨false, 608058144474356⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 275815926606669⟩, ⟨false, 295123826533061⟩), (⟨false, 206404770859525⟩, ⟨false, 212083474774441⟩), (⟨false, 154176967264017⟩, ⟨false, 152623644229015⟩), (⟨false, 114995170200818⟩, ⟨false, 109983676500877⟩), (⟨false, 85670168033740⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7465793129146⟩, ⟨false, 4205388992225⟩, ⟨false, 2376443130451⟩, ⟨false, 1346794321066⟩, ⟨false, 765262105868⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 160946544⟩, ⟨false, 47455392⟩, ⟨false, 14052637⟩, ⟨false, 4177868⟩, ⟨false, 1246691⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 7632480033⟩, ⟨false, 3462360746⟩, ⟨false, 1615631579⟩, ⟨false, 770737096⟩, ⟨false, 373743970⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7537263762219803⟩, ⟨false, 7085191989004518⟩, ⟨false, 6685024412621872⟩, ⟨false, 6328335113520177⟩, ⟨false, 6008428136767234⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_05B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ ⟨497301429, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2318355503741259914⟩ ⟨123, 125⟩ ⟨1, 1⟩ supOwnB0_05B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_05B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_05B0.lowPanels) (congrArg₂ List.append supOwnB0_05B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 40090264247337497⟩, ⟨false, 40090264247337497⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_05B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_05B0.highPanels) (congrArg₂ List.append supOwnB0_05B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ supOwnB0_05B0.c ⟨⟨false, 2318355503741259914⟩, ⟨false, 2318355503741259914⟩⟩ ⟨⟨false, 1238567102091927041⟩, ⟨false, 1238567102091927041⟩⟩ ⟨⟨false, 1394049188083643⟩, ⟨false, 1394049188083643⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_05B0.highPanels)) = [])))))))))
    supOwnB0_05B0_fin

private theorem supOwnB0_05G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨203, 200⟩ ⟨813, 800⟩ ⟨3, 1⟩ ⟨497301429, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2318355503741259914⟩ supOwnB0_05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_05G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_05B0] at hsc
  cases hsc with
  | head => exact supOwnB0_05B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_05Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_05Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_05_head supOwnB0_05_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_05G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_05G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_06_dbase :
    computeStripDBaseHi supOwnB0_06Strip.rhoLo supOwnB0_06Strip.rhoHi supOwnB0_06Strip.R
      supOwnB0_06Strip.bRhoHiHi supOwnB0_06Strip.bRhoLoHi supOwnB0_06Strip.sRhoLo = some ⟨false, 2319319863780866807⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_06Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06G0_head :
    checkSupportHGroupHeader ⟨407, 400⟩ supOwnB0_06G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06B0_bds :
    computeSubcellBounds ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ ⟨994189307, 1000000000⟩ ⟨false, 2319319863780866807⟩ ⟨2457, 2500⟩ ⟨1, 1⟩ supOwnB0_06B0 =
      some (⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩, ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩, ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩, ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_06B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 31513490284426⟩, ⟨false, 26917599947680929⟩), (⟨false, 33554108824163⟩, ⟨false, 26889798459318678⟩), (⟨false, 35587334866129⟩, ⟨false, 26862046359025857⟩), (⟨false, 37613193202443⟩, ⟨false, 26834343543533881⟩), (⟨false, 39631708543244⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_06B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2535049519936318⟩, ⟨false, 70716239943062666⟩), (⟨false, 2593226331210504⟩, ⟨false, 69007814704266279⟩), (⟨false, 2643499060687311⟩, ⟨false, 67365022860180456⟩), (⟨false, 2686565525278833⟩, ⟨false, 65784715968327254⟩), (⟨false, 2723066218654886⟩, ⟨false, 64263849130054381⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_06B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2300011934977189⟩, ⟨false, 10746230700165314⟩), (⟨false, 2183028202206078⟩, ⟨false, 9653025967854169⟩), (⟨false, 2065281916172716⟩, ⟨false, 8675789566739682⟩), (⟨false, 1948418966024897⟩, ⟨false, 7801699150515526⟩), (⟨false, 1833702110199699⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_06B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1153606301276382⟩, ⟨false, 2264417837898393⟩), (⟨false, 989652074923985⟩, ⟨false, 1847892292696522⟩), (⟨false, 846762673519994⟩, ⟨false, 1509432522651866⟩), (⟨false, 722901170158987⟩, ⟨false, 1234120945007936⟩), (⟨false, 616007508221283⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_06B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 278949087725570⟩, ⟨false, 295123826533061⟩), (⟨false, 208767900195105⟩, ⟨false, 212083474774441⟩), (⟨false, 155955464795682⟩, ⟨false, 152623644229015⟩), (⟨false, 116331304411498⟩, ⟨false, 109983676500877⟩), (⟨false, 86672510118818⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_06B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7520488476119⟩, ⟨false, 4237743340031⟩, ⟨false, 2395601801651⟩, ⟨false, 1358149248957⟩, ⟨false, 771997110736⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_06B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 170935582⟩, ⟨false, 50558183⟩, ⟨false, 15018242⟩, ⟨false, 4478885⟩, ⟨false, 1340679⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_06B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8051525931⟩, ⟨false, 3635082189⟩, ⟨false, 1689615400⟩, ⟨false, 803768358⟩, ⟨false, 389101567⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c
      ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_06B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7587027964234236⟩, ⟨false, 7133326040185355⟩, ⟨false, 6731690626920728⟩, ⟨false, 6373669378954966⟩, ⟨false, 6052546060633856⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_06B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ ⟨994189307, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨2457, 2500⟩ ⟨1, 1⟩ supOwnB0_06B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 31513490284426⟩, ⟨false, 26917599947680929⟩), (⟨false, 33554108824163⟩, ⟨false, 26889798459318678⟩), (⟨false, 35587334866129⟩, ⟨false, 26862046359025857⟩), (⟨false, 37613193202443⟩, ⟨false, 26834343543533881⟩), (⟨false, 39631708543244⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2535049519936318⟩, ⟨false, 70716239943062666⟩), (⟨false, 2593226331210504⟩, ⟨false, 69007814704266279⟩), (⟨false, 2643499060687311⟩, ⟨false, 67365022860180456⟩), (⟨false, 2686565525278833⟩, ⟨false, 65784715968327254⟩), (⟨false, 2723066218654886⟩, ⟨false, 64263849130054381⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2300011934977189⟩, ⟨false, 10746230700165314⟩), (⟨false, 2183028202206078⟩, ⟨false, 9653025967854169⟩), (⟨false, 2065281916172716⟩, ⟨false, 8675789566739682⟩), (⟨false, 1948418966024897⟩, ⟨false, 7801699150515526⟩), (⟨false, 1833702110199699⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1153606301276382⟩, ⟨false, 2264417837898393⟩), (⟨false, 989652074923985⟩, ⟨false, 1847892292696522⟩), (⟨false, 846762673519994⟩, ⟨false, 1509432522651866⟩), (⟨false, 722901170158987⟩, ⟨false, 1234120945007936⟩), (⟨false, 616007508221283⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 278949087725570⟩, ⟨false, 295123826533061⟩), (⟨false, 208767900195105⟩, ⟨false, 212083474774441⟩), (⟨false, 155955464795682⟩, ⟨false, 152623644229015⟩), (⟨false, 116331304411498⟩, ⟨false, 109983676500877⟩), (⟨false, 86672510118818⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7520488476119⟩, ⟨false, 4237743340031⟩, ⟨false, 2395601801651⟩, ⟨false, 1358149248957⟩, ⟨false, 771997110736⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 170935582⟩, ⟨false, 50558183⟩, ⟨false, 15018242⟩, ⟨false, 4478885⟩, ⟨false, 1340679⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8051525931⟩, ⟨false, 3635082189⟩, ⟨false, 1689615400⟩, ⟨false, 803768358⟩, ⟨false, 389101567⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7587027964234236⟩, ⟨false, 7133326040185355⟩, ⟨false, 6731690626920728⟩, ⟨false, 6373669378954966⟩, ⟨false, 6052546060633856⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_06B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ ⟨994189307, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2319319863780866807⟩ ⟨2457, 2500⟩ ⟨1, 1⟩ supOwnB0_06B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_06B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_06B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_06B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_06B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_06B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_06B0.lowPanels) (congrArg₂ List.append supOwnB0_06B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 41610845037213594⟩, ⟨false, 41610845037213594⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_06B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_06B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_06B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_06B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_06B0.highPanels) (congrArg₂ List.append supOwnB0_06B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ supOwnB0_06B0.c ⟨⟨false, 2319319863780866807⟩, ⟨false, 2319319863780866807⟩⟩ ⟨⟨false, 1245155224975394739⟩, ⟨false, 1245155224975394739⟩⟩ ⟨⟨false, 1501804257958951⟩, ⟨false, 1501804257958951⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_06B0.highPanels)) = [])))))))))
    supOwnB0_06B0_fin

private theorem supOwnB0_06G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨813, 800⟩ ⟨407, 400⟩ ⟨3, 1⟩ ⟨994189307, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2319319863780866807⟩ supOwnB0_06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_06G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_06B0] at hsc
  cases hsc with
  | head => exact supOwnB0_06B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_06Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_06Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_06_head supOwnB0_06_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_06G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_06G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_07_dbase :
    computeStripDBaseHi supOwnB0_07Strip.rhoLo supOwnB0_07Strip.rhoHi supOwnB0_07Strip.R
      supOwnB0_07Strip.bRhoHiHi supOwnB0_07Strip.bRhoLoHi supOwnB0_07Strip.sRhoLo = some ⟨false, 2320284490145341263⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_07Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07G0_head :
    checkSupportHGroupHeader ⟨163, 160⟩ supOwnB0_07G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07B0_bds :
    computeSubcellBounds ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ ⟨993775987, 1000000000⟩ ⟨false, 2320284490145341263⟩ ⟨98159, 100000⟩ ⟨1, 1⟩ supOwnB0_07B0 =
      some (⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩, ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩, ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩, ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_07B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 32604017445089⟩, ⟨false, 26917599947680929⟩), (⟨false, 34715257905742⟩, ⟨false, 26889798459318678⟩), (⟨false, 36818850807232⟩, ⟨false, 26862046359025857⟩), (⟨false, 38914821797859⟩, ⟨false, 26834343543533881⟩), (⟨false, 41003196441103⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_07B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2598899561970463⟩, ⟨false, 70716218809763110⟩), (⟨false, 2658689423233801⟩, ⟨false, 69007794766331384⟩), (⟨false, 2710370608756435⟩, ⟨false, 67365004049996706⟩), (⟨false, 2754659618679591⟩, ⟨false, 65784698222105564⟩), (⟨false, 2792217076694552⟩, ⟨false, 64263832387613772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_07B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2339481084336144⟩, ⟨false, 10746230700165314⟩), (⟨false, 2220581951301778⟩, ⟨false, 9653025967854169⟩), (⟨false, 2100896678474644⟩, ⟨false, 8675789566739682⟩), (⟨false, 1982099561925061⟩, ⟨false, 7801699150515526⟩), (⟨false, 1865475389531994⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_07B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1168203271884958⟩, ⟨false, 2264417837898393⟩), (⟨false, 1002199272496954⟩, ⟨false, 1847892292696522⟩), (⟨false, 857518310851537⟩, ⟨false, 1509432522651866⟩), (⟨false, 732099662690080⟩, ⟨false, 1234120945007936⟩), (⟨false, 623858814453106⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_07B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 282063884744112⟩, ⟨false, 295123826533061⟩), (⟨false, 211117517822006⟩, ⟨false, 212083474774441⟩), (⟨false, 157724039019227⟩, ⟨false, 152623644229015⟩), (⟨false, 117660161586992⟩, ⟨false, 109983676500877⟩), (⟨false, 87669522299122⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_07B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7575584817761⟩, ⟨false, 4270345881681⟩, ⟨false, 2414914030165⟩, ⟨false, 1369599134202⟩, ⟨false, 778790800887⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_07B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 181498003⟩, ⟨false, 53848848⟩, ⟨false, 16045407⟩, ⟨false, 4800067⟩, ⟨false, 1441273⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_07B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8524436292⟩, ⟨false, 3829547829⟩, ⟨false, 1772461699⟩, ⟨false, 840465686⟩, ⟨false, 406007143⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c
      ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_07B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7636979981710954⟩, ⟨false, 7181644732468061⟩, ⟨false, 6778539596919925⟩, ⟨false, 6419185307754123⟩, ⟨false, 6096845043176799⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_07B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ ⟨993775987, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨98159, 100000⟩ ⟨1, 1⟩ supOwnB0_07B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 32604017445089⟩, ⟨false, 26917599947680929⟩), (⟨false, 34715257905742⟩, ⟨false, 26889798459318678⟩), (⟨false, 36818850807232⟩, ⟨false, 26862046359025857⟩), (⟨false, 38914821797859⟩, ⟨false, 26834343543533881⟩), (⟨false, 41003196441103⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2598899561970463⟩, ⟨false, 70716218809763110⟩), (⟨false, 2658689423233801⟩, ⟨false, 69007794766331384⟩), (⟨false, 2710370608756435⟩, ⟨false, 67365004049996706⟩), (⟨false, 2754659618679591⟩, ⟨false, 65784698222105564⟩), (⟨false, 2792217076694552⟩, ⟨false, 64263832387613772⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2339481084336144⟩, ⟨false, 10746230700165314⟩), (⟨false, 2220581951301778⟩, ⟨false, 9653025967854169⟩), (⟨false, 2100896678474644⟩, ⟨false, 8675789566739682⟩), (⟨false, 1982099561925061⟩, ⟨false, 7801699150515526⟩), (⟨false, 1865475389531994⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1168203271884958⟩, ⟨false, 2264417837898393⟩), (⟨false, 1002199272496954⟩, ⟨false, 1847892292696522⟩), (⟨false, 857518310851537⟩, ⟨false, 1509432522651866⟩), (⟨false, 732099662690080⟩, ⟨false, 1234120945007936⟩), (⟨false, 623858814453106⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 282063884744112⟩, ⟨false, 295123826533061⟩), (⟨false, 211117517822006⟩, ⟨false, 212083474774441⟩), (⟨false, 157724039019227⟩, ⟨false, 152623644229015⟩), (⟨false, 117660161586992⟩, ⟨false, 109983676500877⟩), (⟨false, 87669522299122⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7575584817761⟩, ⟨false, 4270345881681⟩, ⟨false, 2414914030165⟩, ⟨false, 1369599134202⟩, ⟨false, 778790800887⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 181498003⟩, ⟨false, 53848848⟩, ⟨false, 16045407⟩, ⟨false, 4800067⟩, ⟨false, 1441273⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8524436292⟩, ⟨false, 3829547829⟩, ⟨false, 1772461699⟩, ⟨false, 840465686⟩, ⟨false, 406007143⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7636979981710954⟩, ⟨false, 7181644732468061⟩, ⟨false, 6778539596919925⟩, ⟨false, 6419185307754123⟩, ⟨false, 6096845043176799⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_07B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ ⟨993775987, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2320284490145341263⟩ ⟨98159, 100000⟩ ⟨1, 1⟩ supOwnB0_07B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_07B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_07B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_07B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_07B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_07B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_07B0.lowPanels) (congrArg₂ List.append supOwnB0_07B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 43078780909552133⟩, ⟨false, 43078780909552133⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_07B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_07B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_07B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_07B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_07B0.highPanels) (congrArg₂ List.append supOwnB0_07B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ supOwnB0_07B0.c ⟨⟨false, 2320284490145341263⟩, ⟨false, 2320284490145341263⟩⟩ ⟨⟨false, 1251743347858862433⟩, ⟨false, 1251743347858862433⟩⟩ ⟨⟨false, 1609633749772085⟩, ⟨false, 1609633749772085⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_07B0.highPanels)) = [])))))))))
    supOwnB0_07B0_fin

private theorem supOwnB0_07G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨407, 400⟩ ⟨163, 160⟩ ⟨3, 1⟩ ⟨993775987, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2320284490145341263⟩ supOwnB0_07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_07G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_07B0] at hsc
  cases hsc with
  | head => exact supOwnB0_07B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_07Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_07Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_07_head supOwnB0_07_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_07G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_07G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
