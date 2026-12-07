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

private theorem supOwnBN_06_dbase :
    computeStripDBaseHi supOwnBN_06Strip.rhoLo supOwnBN_06Strip.rhoHi supOwnBN_06Strip.R
      supOwnBN_06Strip.bRhoHiHi supOwnBN_06Strip.bRhoLoHi supOwnBN_06Strip.sRhoLo = some ⟨false, 2407185033135407696⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_06Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06G0_head :
    checkSupportHGroupHeader ⟨113, 100⟩ supOwnBN_06G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06B0_bds :
    computeSubcellBounds ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ ⟨957900193, 1000000000⟩ ⟨false, 2407185033135407696⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ supOwnBN_06B0 =
      some (⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩, ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩, ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩, ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_06B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 77034981744283⟩, ⟨false, 26949121391011822⟩), (⟨false, 82034517577841⟩, ⟨false, 26923363835177549⟩), (⟨false, 87017335156657⟩, ⟨false, 26897648603291182⟩), (⟨false, 91983486338193⟩, ⟨false, 26871975613508659⟩), (⟨false, 96933022821298⟩, ⟨false, 26846344784156374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_06B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5612221314119971⟩, ⟨false, 72732884269962959⟩), (⟨false, 5763659137414748⟩, ⟨false, 71078556870139383⟩), (⟨false, 5898197425198140⟩, ⟨false, 69483736108912416⟩), (⟨false, 6017179571584567⟩, ⟨false, 67945769992343404⟩), (⟨false, 6121827982415855⟩, ⟨false, 66462204859414478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_06B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4258582970523150⟩, ⟨false, 11420327135690056⟩), (⟨false, 4096748392332013⟩, ⟨false, 10364938151075401⟩), (⟨false, 3927323429371927⟩, ⟨false, 9410558830931206⟩), (⟨false, 3753451868243048⟩, ⟨false, 8547183034717913⟩), (⟨false, 3577698691645372⟩, ⟨false, 7765828621389966⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_06B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2451706391113763⟩, ⟨false, 3280705801199039⟩), (⟨false, 2174081796600581⟩, ⟨false, 2755991407593225⟩), (⟨false, 1921814283441879⟩, ⟨false, 2316668452122409⟩), (⟨false, 1694205941745611⟩, ⟨false, 1948592393372800⟩), (⟨false, 1490049919491276⟩, ⟨false, 1640003413093359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_06B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 872142471588429⟩, ⟨false, 663250700470177⟩), (⟨false, 695056039726284⟩, ⟨false, 504070343491017⟩), (⟨false, 552552035031206⟩, ⟨false, 383453802690572⟩), (⟨false, 438362929020291⟩, ⟨false, 291967305468432⟩), (⟨false, 347183007726638⟩, ⟨false, 222507845389135⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_06B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 84530327356201⟩, ⟨false, 54588316572514⟩, ⟨false, 35360276674946⟩, ⟨false, 22968562657119⟩, ⟨false, 14956987344135⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_06B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 93962036833⟩, ⟨false, 39180074538⟩, ⟨false, 16408226238⟩, ⟨false, 6899650862⟩, ⟨false, 2912389515⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_06B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 86196320549⟩, ⟨false, 37943357803⟩, ⟨false, 17012394135⟩, ⟨false, 7781428149⟩, ⟨false, 3634943630⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c
      ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_06B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8250226032922661⟩, ⟨false, 7713459653619677⟩, ⟨false, 7243812219609720⟩, ⟨false, 6829056544052348⟩, ⟨false, 6460167967155035⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_06B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ ⟨957900193, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ supOwnBN_06B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 77034981744283⟩, ⟨false, 26949121391011822⟩), (⟨false, 82034517577841⟩, ⟨false, 26923363835177549⟩), (⟨false, 87017335156657⟩, ⟨false, 26897648603291182⟩), (⟨false, 91983486338193⟩, ⟨false, 26871975613508659⟩), (⟨false, 96933022821298⟩, ⟨false, 26846344784156374⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5612221314119971⟩, ⟨false, 72732884269962959⟩), (⟨false, 5763659137414748⟩, ⟨false, 71078556870139383⟩), (⟨false, 5898197425198140⟩, ⟨false, 69483736108912416⟩), (⟨false, 6017179571584567⟩, ⟨false, 67945769992343404⟩), (⟨false, 6121827982415855⟩, ⟨false, 66462204859414478⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4258582970523150⟩, ⟨false, 11420327135690056⟩), (⟨false, 4096748392332013⟩, ⟨false, 10364938151075401⟩), (⟨false, 3927323429371927⟩, ⟨false, 9410558830931206⟩), (⟨false, 3753451868243048⟩, ⟨false, 8547183034717913⟩), (⟨false, 3577698691645372⟩, ⟨false, 7765828621389966⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2451706391113763⟩, ⟨false, 3280705801199039⟩), (⟨false, 2174081796600581⟩, ⟨false, 2755991407593225⟩), (⟨false, 1921814283441879⟩, ⟨false, 2316668452122409⟩), (⟨false, 1694205941745611⟩, ⟨false, 1948592393372800⟩), (⟨false, 1490049919491276⟩, ⟨false, 1640003413093359⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 872142471588429⟩, ⟨false, 663250700470177⟩), (⟨false, 695056039726284⟩, ⟨false, 504070343491017⟩), (⟨false, 552552035031206⟩, ⟨false, 383453802690572⟩), (⟨false, 438362929020291⟩, ⟨false, 291967305468432⟩), (⟨false, 347183007726638⟩, ⟨false, 222507845389135⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 84530327356201⟩, ⟨false, 54588316572514⟩, ⟨false, 35360276674946⟩, ⟨false, 22968562657119⟩, ⟨false, 14956987344135⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 93962036833⟩, ⟨false, 39180074538⟩, ⟨false, 16408226238⟩, ⟨false, 6899650862⟩, ⟨false, 2912389515⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 86196320549⟩, ⟨false, 37943357803⟩, ⟨false, 17012394135⟩, ⟨false, 7781428149⟩, ⟨false, 3634943630⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8250226032922661⟩, ⟨false, 7713459653619677⟩, ⟨false, 7243812219609720⟩, ⟨false, 6829056544052348⟩, ⟨false, 6460167967155035⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_06B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ ⟨957900193, 1000000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2407185033135407696⟩ ⟨17699, 20000⟩ ⟨1, 1⟩ supOwnBN_06B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_06B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_06B0.lowPanels) (congrArg₂ List.append supOwnBN_06B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 115184369214053782⟩, ⟨false, 115184369214053782⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_06B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_06B0.highPanels) (congrArg₂ List.append supOwnBN_06B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ supOwnBN_06B0.c ⟨⟨false, 2407185033135407696⟩, ⟨false, 2407185033135407696⟩⟩ ⟨⟨false, 1838086284487487467⟩, ⟨false, 1838086284487487467⟩⟩ ⟨⟨false, 11507668872707631⟩, ⟨false, 11507668872707631⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_06B0.highPanels)) = [])))))))))
    supOwnBN_06B0_fin

private theorem supOwnBN_06G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨9, 8⟩ ⟨113, 100⟩ ⟨3, 1⟩ ⟨957900193, 1000000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2407185033135407696⟩ supOwnBN_06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_06G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_06B0] at hsc
  cases hsc with
  | head => exact supOwnBN_06B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_06Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_06Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_06_head supOwnBN_06_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_06G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_06G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_07_dbase :
    computeStripDBaseHi supOwnBN_07Strip.rhoLo supOwnBN_07Strip.rhoHi supOwnBN_07Strip.R
      supOwnBN_07Strip.bRhoHiHi supOwnBN_07Strip.bRhoLoHi supOwnBN_07Strip.sRhoLo = some ⟨false, 2415096476192504762⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_07Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07G0_head :
    checkSupportHGroupHeader ⟨57, 50⟩ supOwnBN_07G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07B0_bds :
    computeSubcellBounds ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ ⟨238690569, 250000000⟩ ⟨false, 2415096476192504762⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ supOwnBN_07B0 =
      some (⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩, ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩, ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩, ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_07B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 80046349098060⟩, ⟨false, 26949121391011822⟩), (⟨false, 85241323191496⟩, ⟨false, 26923363835177549⟩), (⟨false, 90418925728135⟩, ⟨false, 26897648603291182⟩), (⟨false, 95579210591967⟩, ⟨false, 26871975613508659⟩), (⟨false, 100722231502170⟩, ⟨false, 26846344784156374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_07B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5822800754001249⟩, ⟨false, 72732884269962959⟩), (⟨false, 5980010071666429⟩, ⟨false, 71078556870139383⟩), (⟨false, 6119689054571792⟩, ⟨false, 69483736108912416⟩), (⟨false, 6243231456231576⟩, ⟨false, 67945769992343404⟩), (⟨false, 6351904717916032⟩, ⟨false, 66462204859414478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_07B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4408072534131555⟩, ⟨false, 11420327135690056⟩), (⟨false, 4240617984670411⟩, ⟨false, 10364938151075401⟩), (⟨false, 4065298485745158⟩, ⟨false, 9410558830931206⟩), (⟨false, 3885368467075220⟩, ⟨false, 8547183034717913⟩), (⟨false, 3703483386411254⟩, ⟨false, 7765828621389966⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_07B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2531528532726373⟩, ⟨false, 3280705801199039⟩), (⟨false, 2244849890108527⟩, ⟨false, 2755991407593225⟩), (⟨false, 1984349755850062⟩, ⟨false, 2316668452122409⟩), (⟨false, 1749356797374990⟩, ⟨false, 1948592393372800⟩), (⟨false, 1538738703480279⟩, ⟨false, 1640003413093359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_07B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 896154215902780⟩, ⟨false, 663250735044268⟩), (⟨false, 714524725919729⟩, ⟨false, 504070369723205⟩), (⟨false, 568316383901537⟩, ⟨false, 383453822593559⟩), (⟨false, 451079344383917⟩, ⟨false, 291967320569304⟩), (⟨false, 357273502293533⟩, ⟨false, 222507856846526⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_07B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 87658967180449⟩, ⟨false, 56704193660280⟩, ⟨false, 36792747299800⟩, ⟨false, 23939312113063⟩, ⟨false, 15615429024945⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_07B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 120336561856⟩, ⟨false, 50675686598⟩, ⟨false, 21425884769⟩, ⟨false, 9093590306⟩, ⟨false, 3873540006⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_07B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 116621185679⟩, ⟨false, 52079668004⟩, ⟨false, 23645061139⟩, ⟨false, 10930593598⟩, ⟨false, 5151011533⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c
      ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_07B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8797718634865167⟩, ⟨false, 8230166584528821⟩, ⟨false, 7733215630451243⟩, ⟨false, 7294529048293733⟩, ⟨false, 6904371391189417⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_07B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ ⟨238690569, 250000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ supOwnBN_07B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 80046349098060⟩, ⟨false, 26949121391011822⟩), (⟨false, 85241323191496⟩, ⟨false, 26923363835177549⟩), (⟨false, 90418925728135⟩, ⟨false, 26897648603291182⟩), (⟨false, 95579210591967⟩, ⟨false, 26871975613508659⟩), (⟨false, 100722231502170⟩, ⟨false, 26846344784156374⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 5822800754001249⟩, ⟨false, 72732884269962959⟩), (⟨false, 5980010071666429⟩, ⟨false, 71078556870139383⟩), (⟨false, 6119689054571792⟩, ⟨false, 69483736108912416⟩), (⟨false, 6243231456231576⟩, ⟨false, 67945769992343404⟩), (⟨false, 6351904717916032⟩, ⟨false, 66462204859414478⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4408072534131555⟩, ⟨false, 11420327135690056⟩), (⟨false, 4240617984670411⟩, ⟨false, 10364938151075401⟩), (⟨false, 4065298485745158⟩, ⟨false, 9410558830931206⟩), (⟨false, 3885368467075220⟩, ⟨false, 8547183034717913⟩), (⟨false, 3703483386411254⟩, ⟨false, 7765828621389966⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2531528532726373⟩, ⟨false, 3280705801199039⟩), (⟨false, 2244849890108527⟩, ⟨false, 2755991407593225⟩), (⟨false, 1984349755850062⟩, ⟨false, 2316668452122409⟩), (⟨false, 1749356797374990⟩, ⟨false, 1948592393372800⟩), (⟨false, 1538738703480279⟩, ⟨false, 1640003413093359⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 896154215902780⟩, ⟨false, 663250735044268⟩), (⟨false, 714524725919729⟩, ⟨false, 504070369723205⟩), (⟨false, 568316383901537⟩, ⟨false, 383453822593559⟩), (⟨false, 451079344383917⟩, ⟨false, 291967320569304⟩), (⟨false, 357273502293533⟩, ⟨false, 222507856846526⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 87658967180449⟩, ⟨false, 56704193660280⟩, ⟨false, 36792747299800⟩, ⟨false, 23939312113063⟩, ⟨false, 15615429024945⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 120336561856⟩, ⟨false, 50675686598⟩, ⟨false, 21425884769⟩, ⟨false, 9093590306⟩, ⟨false, 3873540006⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 116621185679⟩, ⟨false, 52079668004⟩, ⟨false, 23645061139⟩, ⟨false, 10930593598⟩, ⟨false, 5151011533⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8797718634865167⟩, ⟨false, 8230166584528821⟩, ⟨false, 7733215630451243⟩, ⟨false, 7294529048293733⟩, ⟨false, 6904371391189417⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_07B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ ⟨238690569, 250000000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2415096476192504762⟩ ⟨87719, 100000⟩ ⟨1, 1⟩ supOwnBN_07B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_07B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_07B0.lowPanels) (congrArg₂ List.append supOwnBN_07B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 119696259699124504⟩, ⟨false, 119696259699124504⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_07B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_07B0.highPanels) (congrArg₂ List.append supOwnBN_07B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ supOwnBN_07B0.c ⟨⟨false, 2415096476192504762⟩, ⟨false, 2415096476192504762⟩⟩ ⟨⟨false, 1890791267555229044⟩, ⟨false, 1890791267555229044⟩⟩ ⟨⟨false, 12426860396576534⟩, ⟨false, 12426860396576534⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_07B0.highPanels)) = [])))))))))
    supOwnBN_07B0_fin

private theorem supOwnBN_07G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨113, 100⟩ ⟨57, 50⟩ ⟨3, 1⟩ ⟨238690569, 250000000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2415096476192504762⟩ supOwnBN_07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_07G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_07B0] at hsc
  cases hsc with
  | head => exact supOwnBN_07B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_07Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_07Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_07_head supOwnBN_07_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_07G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_07G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnBN_08_dbase :
    computeStripDBaseHi supOwnBN_08Strip.rhoLo supOwnBN_08Strip.rhoHi supOwnBN_08Strip.R
      supOwnBN_08Strip.bRhoHiHi supOwnBN_08Strip.bRhoLoHi supOwnBN_08Strip.sRhoLo = some ⟨false, 2423024181207424308⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_08Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_08G0_head :
    checkSupportHGroupHeader ⟨23, 20⟩ supOwnBN_08G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_08B0_bds :
    computeSubcellBounds ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ ⟨14869351, 15625000⟩ ⟨false, 2423024181207424308⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ supOwnBN_08B0 =
      some (⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩, ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩, ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩, ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_08B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 82962904309562⟩, ⟨false, 26949121391011822⟩), (⟨false, 88347163816266⟩, ⟨false, 26923363835177549⟩), (⟨false, 93713419090900⟩, ⟨false, 26897648603291182⟩), (⟨false, 99061725979831⟩, ⟨false, 26871975613508659⟩), (⟨false, 104392140158615⟩, ⟨false, 26846344784156374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_08B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 6026024970704729⟩, ⟨false, 72732884269962959⟩), (⟨false, 6188821561342737⟩, ⟨false, 71078556870139383⟩), (⟨false, 6333479234243881⟩, ⟨false, 69483736108912416⟩), (⟨false, 6461440575096187⟩, ⟨false, 67945769992343404⟩), (⟨false, 6574016386818250⟩, ⟨false, 66462204859414478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_08B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4551866600580809⟩, ⟨false, 11420327135690056⟩), (⟨false, 4379052512501769⟩, ⟨false, 10364938151075401⟩), (⟨false, 4198104476783522⟩, ⟨false, 9410558830931206⟩), (⟨false, 4012383376258741⟩, ⟨false, 8547183034717913⟩), (⟨false, 3824631806384958⟩, ⟨false, 7765828621389966⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_08B0.lowPanels = [some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2608492428159499⟩, ⟨false, 3280705801199039⟩), (⟨false, 2313145545807413⟩, ⟨false, 2755991407593225⟩), (⟨false, 2044907653100704⟩, ⟨false, 2316668452122409⟩), (⟨false, 1803110407010419⟩, ⟨false, 1948592393372800⟩), (⟨false, 1586342029081043⟩, ⟨false, 1640003413093359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_08B0.lowPanels = [some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 925324809130709⟩, ⟨false, 663250735044268⟩), (⟨false, 738429577188554⟩, ⟨false, 504070369723205⟩), (⟨false, 587726559800171⟩, ⟨false, 383453822593559⟩), (⟨false, 466602420579389⟩, ⟨false, 291967320569304⟩), (⟨false, 369636224584892⟩, ⟨false, 222507856846526⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_08B0.highPanels = [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 90909970029525⟩, ⟨false, 58906161477974⟩, ⟨false, 38285760372656⟩, ⟨false, 24952626479064⟩, ⟨false, 16303791677483⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_08B0.highPanels = [some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 154215563572⟩, ⟨false, 65649205514⟩, ⟨false, 28048771200⟩, ⟨false, 12026345340⟩, ⟨false, 5174133337⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_08B0.highPanels = [some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 156101650096⟩, ⟨false, 70737140523⟩, ⟨false, 32537759115⟩, ⟨false, 15213643648⟩, ⟨false, 7239408391⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c
      ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_08B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9425584908857505⟩, ⟨false, 8824528940768992⟩, ⟨false, 8297161360658611⟩, ⟨false, 7831615095598974⟩, ⟨false, 7417315909855147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnBN_08B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ ⟨14869351, 15625000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ supOwnBN_08B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 82962904309562⟩, ⟨false, 26949121391011822⟩), (⟨false, 88347163816266⟩, ⟨false, 26923363835177549⟩), (⟨false, 93713419090900⟩, ⟨false, 26897648603291182⟩), (⟨false, 99061725979831⟩, ⟨false, 26871975613508659⟩), (⟨false, 104392140158615⟩, ⟨false, 26846344784156374⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 6026024970704729⟩, ⟨false, 72732884269962959⟩), (⟨false, 6188821561342737⟩, ⟨false, 71078556870139383⟩), (⟨false, 6333479234243881⟩, ⟨false, 69483736108912416⟩), (⟨false, 6461440575096187⟩, ⟨false, 67945769992343404⟩), (⟨false, 6574016386818250⟩, ⟨false, 66462204859414478⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨53, 300⟩, [(⟨false, 4551866600580809⟩, ⟨false, 11420327135690056⟩), (⟨false, 4379052512501769⟩, ⟨false, 10364938151075401⟩), (⟨false, 4198104476783522⟩, ⟨false, 9410558830931206⟩), (⟨false, 4012383376258741⟩, ⟨false, 8547183034717913⟩), (⟨false, 3824631806384958⟩, ⟨false, 7765828621389966⟩)]⟩,
      some ⟨⟨53, 300⟩, ⟨137, 600⟩, [(⟨false, 2608492428159499⟩, ⟨false, 3280705801199039⟩), (⟨false, 2313145545807413⟩, ⟨false, 2755991407593225⟩), (⟨false, 2044907653100704⟩, ⟨false, 2316668452122409⟩), (⟨false, 1803110407010419⟩, ⟨false, 1948592393372800⟩), (⟨false, 1586342029081043⟩, ⟨false, 1640003413093359⟩)]⟩,
      some ⟨⟨137, 600⟩, ⟨7, 25⟩, [(⟨false, 925324809130709⟩, ⟨false, 663250735044268⟩), (⟨false, 738429577188554⟩, ⟨false, 504070369723205⟩), (⟨false, 587726559800171⟩, ⟨false, 383453822593559⟩), (⟨false, 466602420579389⟩, ⟨false, 291967320569304⟩), (⟨false, 369636224584892⟩, ⟨false, 222507856846526⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨59, 150⟩, [⟨false, 90909970029525⟩, ⟨false, 58906161477974⟩, ⟨false, 38285760372656⟩, ⟨false, 24952626479064⟩, ⟨false, 16303791677483⟩]⟩,
      some ⟨⟨59, 150⟩, ⟨38, 75⟩, [⟨false, 154215563572⟩, ⟨false, 65649205514⟩, ⟨false, 28048771200⟩, ⟨false, 12026345340⟩, ⟨false, 5174133337⟩]⟩,
      some ⟨⟨38, 75⟩, ⟨31, 50⟩, [⟨false, 156101650096⟩, ⟨false, 70737140523⟩, ⟨false, 32537759115⟩, ⟨false, 15213643648⟩, ⟨false, 7239408391⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 9425584908857505⟩, ⟨false, 8824528940768992⟩, ⟨false, 8297161360658611⟩, ⟨false, 7831615095598974⟩, ⟨false, 7417315909855147⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnBN_08B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ ⟨14869351, 15625000⟩
      ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2423024181207424308⟩ ⟨21739, 25000⟩ ⟨1, 1⟩ supOwnBN_08B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnBN_08B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_08B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_08B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_08B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_08B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnBN_08B0.lowPanels) (congrArg₂ List.append supOwnBN_08B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 124066983992942888⟩, ⟨false, 124066983992942888⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnBN_08B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_08B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_08B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_08B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnBN_08B0.highPanels) (congrArg₂ List.append supOwnBN_08B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ supOwnBN_08B0.c ⟨⟨false, 2423024181207424308⟩, ⟨false, 2423024181207424308⟩⟩ ⟨⟨false, 1943496250622970622⟩, ⟨false, 1943496250622970622⟩⟩ ⟨⟨false, 13350966614465327⟩, ⟨false, 13350966614465327⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnBN_08B0.highPanels)) = [])))))))))
    supOwnBN_08B0_fin

private theorem supOwnBN_08G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨57, 50⟩ ⟨23, 20⟩ ⟨3, 1⟩ ⟨14869351, 15625000⟩ ⟨1, 1024⟩ ⟨827, 2000⟩ ⟨false, 2423024181207424308⟩ supOwnBN_08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnBN_08G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnBN_08B0] at hsc
  cases hsc with
  | head => exact supOwnBN_08B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnBN_08Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨827, 2000⟩ supOwnBN_08Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnBN_08_head supOwnBN_08_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnBN_08G0] at hgrp
  cases hgrp with
  | head => exact supOwnBN_08G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
