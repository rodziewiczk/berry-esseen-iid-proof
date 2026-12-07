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

private theorem supOwnB0_08_dbase :
    computeStripDBaseHi supOwnB0_08Strip.rhoLo supOwnB0_08Strip.rhoHi supOwnB0_08Strip.R
      supOwnB0_08Strip.bRhoHiHi supOwnB0_08Strip.bRhoLoHi supOwnB0_08Strip.sRhoLo = some ⟨false, 2321249380528840275⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_08Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08G0_head :
    checkSupportHGroupHeader ⟨51, 50⟩ supOwnB0_08G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08B0_bds :
    computeSubcellBounds ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ ⟨62085181, 62500000⟩ ⟨false, 2321249380528840275⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ supOwnB0_08B0 =
      some (⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩, ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩, ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩, ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_08B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 33659947287772⟩, ⟨false, 26917599947680929⟩), (⟨false, 35839568981700⟩, ⟨false, 26889798459318678⟩), (⟨false, 38011296124170⟩, ⟨false, 26862046359025857⟩), (⟨false, 40175155192541⟩, ⟨false, 26834343543533881⟩), (⟨false, 42331172576621⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_08B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2661114169811274⟩, ⟨false, 70716218809763110⟩), (⟨false, 2722514215835630⟩, ⟨false, 69007794766331384⟩), (⟨false, 2775618983168292⟩, ⟨false, 67365004049996706⟩), (⟨false, 2821160679178984⟩, ⟨false, 65784698222105564⟩), (⟨false, 2859814895850305⟩, ⟨false, 64263832387613772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_08B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2378314372579328⟩, ⟨false, 10746230700165314⟩), (⟨false, 2257529016703284⟩, ⟨false, 9653025967854169⟩), (⟨false, 2135934491280484⟩, ⟨false, 8675789566739682⟩), (⟨false, 2015233041879625⟩, ⟨false, 7801699150515526⟩), (⟨false, 1896731127315757⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_08B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1182628654971179⟩, ⟨false, 2264417837898393⟩), (⟨false, 1014598190592868⟩, ⟨false, 1847892292696522⟩), (⟨false, 868146144426175⟩, ⟨false, 1509432522651866⟩), (⟨false, 741188242077552⟩, ⟨false, 1234120945007936⟩), (⟨false, 631615770251024⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_08B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 285161005639776⟩, ⟨false, 295123826533061⟩), (⟨false, 213454140462899⟩, ⟨false, 212083474774441⟩), (⟨false, 159483077323418⟩, ⟨false, 152623644229015⟩), (⟨false, 118982031724223⟩, ⟨false, 109983676500877⟩), (⟨false, 88661421403909⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_08B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7631085341155⟩, ⟨false, 4303198649235⟩, ⟨false, 2434381112141⟩, ⟨false, 1381144803684⟩, ⟨false, 785643703780⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_08B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 192664891⟩, ⟨false, 57338067⟩, ⟨false, 17137804⟩, ⟨false, 5142675⟩, ⟨false, 1548900⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_08B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8947288648⟩, ⟨false, 4069836179⟩, ⟨false, 1902790921⟩, ⟨false, 909110604⟩, ⟨false, 441470952⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c
      ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_08B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7687120522408852⟩, ⟨false, 7230148402844781⟩, ⟨false, 6825571410484555⟩, ⟨false, 6464882822150299⟩, ⟨false, 6141324897326182⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_08B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ ⟨62085181, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ supOwnB0_08B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 33659947287772⟩, ⟨false, 26917599947680929⟩), (⟨false, 35839568981700⟩, ⟨false, 26889798459318678⟩), (⟨false, 38011296124170⟩, ⟨false, 26862046359025857⟩), (⟨false, 40175155192541⟩, ⟨false, 26834343543533881⟩), (⟨false, 42331172576621⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2661114169811274⟩, ⟨false, 70716218809763110⟩), (⟨false, 2722514215835630⟩, ⟨false, 69007794766331384⟩), (⟨false, 2775618983168292⟩, ⟨false, 67365004049996706⟩), (⟨false, 2821160679178984⟩, ⟨false, 65784698222105564⟩), (⟨false, 2859814895850305⟩, ⟨false, 64263832387613772⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2378314372579328⟩, ⟨false, 10746230700165314⟩), (⟨false, 2257529016703284⟩, ⟨false, 9653025967854169⟩), (⟨false, 2135934491280484⟩, ⟨false, 8675789566739682⟩), (⟨false, 2015233041879625⟩, ⟨false, 7801699150515526⟩), (⟨false, 1896731127315757⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1182628654971179⟩, ⟨false, 2264417837898393⟩), (⟨false, 1014598190592868⟩, ⟨false, 1847892292696522⟩), (⟨false, 868146144426175⟩, ⟨false, 1509432522651866⟩), (⟨false, 741188242077552⟩, ⟨false, 1234120945007936⟩), (⟨false, 631615770251024⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 285161005639776⟩, ⟨false, 295123826533061⟩), (⟨false, 213454140462899⟩, ⟨false, 212083474774441⟩), (⟨false, 159483077323418⟩, ⟨false, 152623644229015⟩), (⟨false, 118982031724223⟩, ⟨false, 109983676500877⟩), (⟨false, 88661421403909⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7631085341155⟩, ⟨false, 4303198649235⟩, ⟨false, 2434381112141⟩, ⟨false, 1381144803684⟩, ⟨false, 785643703780⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 192664891⟩, ⟨false, 57338067⟩, ⟨false, 17137804⟩, ⟨false, 5142675⟩, ⟨false, 1548900⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 8947288648⟩, ⟨false, 4069836179⟩, ⟨false, 1902790921⟩, ⟨false, 909110604⟩, ⟨false, 441470952⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7687120522408852⟩, ⟨false, 7230148402844781⟩, ⟨false, 6825571410484555⟩, ⟨false, 6464882822150299⟩, ⟨false, 6141324897326182⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_08B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ ⟨62085181, 62500000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2321249380528840275⟩ ⟨98039, 100000⟩ ⟨1, 1⟩ supOwnB0_08B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_08B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_08B0.lowPanels) (congrArg₂ List.append supOwnB0_08B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 44499283984255726⟩, ⟨false, 44499283984255726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_08B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_08B0.highPanels) (congrArg₂ List.append supOwnB0_08B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ supOwnB0_08B0.c ⟨⟨false, 2321249380528840275⟩, ⟨false, 2321249380528840275⟩⟩ ⟨⟨false, 1258331470742330131⟩, ⟨false, 1258331470742330131⟩⟩ ⟨⟨false, 1717537809121440⟩, ⟨false, 1717537809121440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_08B0.highPanels)) = [])))))))))
    supOwnB0_08B0_fin

private theorem supOwnB0_08G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨163, 160⟩ ⟨51, 50⟩ ⟨3, 1⟩ ⟨62085181, 62500000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2321249380528840275⟩ supOwnB0_08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_08G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_08B0] at hsc
  cases hsc with
  | head => exact supOwnB0_08B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_08Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_08Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_08_head supOwnB0_08_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_08G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_08G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_09_dbase :
    computeStripDBaseHi supOwnB0_09Strip.rhoLo supOwnB0_09Strip.rhoHi supOwnB0_09Strip.R
      supOwnB0_09Strip.bRhoHiHi supOwnB0_09Strip.bRhoLoHi supOwnB0_09Strip.sRhoLo = some ⟨false, 2322214537237206851⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_09Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09G0_head :
    checkSupportHGroupHeader ⟨817, 800⟩ supOwnB0_09G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09B0_bds :
    computeSubcellBounds ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ ⟨248237509, 250000000⟩ ⟨false, 2322214537237206851⟩ ⟨97919, 100000⟩ ⟨1, 1⟩ supOwnB0_09B0 =
      some (⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩, ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩, ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩, ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_09B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 34684439212023⟩, ⟨false, 26917599947680929⟩), (⟨false, 36930406085388⟩, ⟨false, 26889798459318678⟩), (⟨false, 39168238749189⟩, ⟨false, 26862046359025857⟩), (⟨false, 41397964485221⟩, ⟨false, 26834343543533881⟩), (⟨false, 43619610485055⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_09B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2721900800785746⟩, ⟨false, 70716197199184076⟩), (⟨false, 2784809852669968⟩, ⟨false, 69007774553004278⟩), (⟨false, 2839233899548682⟩, ⟨false, 67364985143580915⟩), (⟨false, 2885918527234466⟩, ⟨false, 65784680538101532⟩), (⟨false, 2925554911278584⟩, ⟨false, 64263815846985338⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_09B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2416542966697059⟩, ⟨false, 10746230700165314⟩), (⟨false, 2293899199071718⟩, ⟨false, 9653025967854169⟩), (⟨false, 2170423754569416⟩, ⟨false, 8675789566739682⟩), (⟨false, 2047846393325739⟩, ⟨false, 7801699150515526⟩), (⟨false, 1927494904369423⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_09B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1196888714153815⟩, ⟨false, 2264417837898393⟩), (⟨false, 1026854250246497⟩, ⟨false, 1847892292696522⟩), (⟨false, 878650853195751⟩, ⟨false, 1509432522651866⟩), (⟨false, 750170937384141⟩, ⟨false, 1234120945007936⟩), (⟨false, 639281838170186⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_09B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 288241099068842⟩, ⟨false, 295123826533061⟩), (⟨false, 215778255283578⟩, ⟨false, 212083474774441⟩), (⟨false, 161232944924584⟩, ⟨false, 152623644229015⟩), (⟨false, 120297188214754⟩, ⟨false, 109983676500877⟩), (⟨false, 89648411843335⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_09B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7686993122892⟩, ⟨false, 4336303616999⟩, ⟨false, 2454004314026⟩, ⟨false, 1392787069336⟩, ⟨false, 792556339546⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_09B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 204469042⟩, ⟨false, 61037104⟩, ⟨false, 18299310⟩, ⟨false, 5508049⟩, ⟨false, 1664027⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_09B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9383021153⟩, ⟨false, 4252745712⟩, ⟨false, 1982718435⟩, ⟨false, 945521221⟩, ⟨false, 458720492⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c
      ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_09B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7737492817751052⟩, ⟨false, 7278837702492960⟩, ⟨false, 6872786437951885⟩, ⟨false, 6510762101935872⟩, ⟨false, 6185985674101625⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_09B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ ⟨248237509, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨97919, 100000⟩ ⟨1, 1⟩ supOwnB0_09B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 34684439212023⟩, ⟨false, 26917599947680929⟩), (⟨false, 36930406085388⟩, ⟨false, 26889798459318678⟩), (⟨false, 39168238749189⟩, ⟨false, 26862046359025857⟩), (⟨false, 41397964485221⟩, ⟨false, 26834343543533881⟩), (⟨false, 43619610485055⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2721900800785746⟩, ⟨false, 70716197199184076⟩), (⟨false, 2784809852669968⟩, ⟨false, 69007774553004278⟩), (⟨false, 2839233899548682⟩, ⟨false, 67364985143580915⟩), (⟨false, 2885918527234466⟩, ⟨false, 65784680538101532⟩), (⟨false, 2925554911278584⟩, ⟨false, 64263815846985338⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2416542966697059⟩, ⟨false, 10746230700165314⟩), (⟨false, 2293899199071718⟩, ⟨false, 9653025967854169⟩), (⟨false, 2170423754569416⟩, ⟨false, 8675789566739682⟩), (⟨false, 2047846393325739⟩, ⟨false, 7801699150515526⟩), (⟨false, 1927494904369423⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1196888714153815⟩, ⟨false, 2264417837898393⟩), (⟨false, 1026854250246497⟩, ⟨false, 1847892292696522⟩), (⟨false, 878650853195751⟩, ⟨false, 1509432522651866⟩), (⟨false, 750170937384141⟩, ⟨false, 1234120945007936⟩), (⟨false, 639281838170186⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 288241099068842⟩, ⟨false, 295123826533061⟩), (⟨false, 215778255283578⟩, ⟨false, 212083474774441⟩), (⟨false, 161232944924584⟩, ⟨false, 152623644229015⟩), (⟨false, 120297188214754⟩, ⟨false, 109983676500877⟩), (⟨false, 89648411843335⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7686993122892⟩, ⟨false, 4336303616999⟩, ⟨false, 2454004314026⟩, ⟨false, 1392787069336⟩, ⟨false, 792556339546⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 204469042⟩, ⟨false, 61037104⟩, ⟨false, 18299310⟩, ⟨false, 5508049⟩, ⟨false, 1664027⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9383021153⟩, ⟨false, 4252745712⟩, ⟨false, 1982718435⟩, ⟨false, 945521221⟩, ⟨false, 458720492⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7737492817751052⟩, ⟨false, 7278837702492960⟩, ⟨false, 6872786437951885⟩, ⟨false, 6510762101935872⟩, ⟨false, 6185985674101625⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_09B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ ⟨248237509, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2322214537237206851⟩ ⟨97919, 100000⟩ ⟨1, 1⟩ supOwnB0_09B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_09B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_09B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_09B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_09B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_09B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_09B0.lowPanels) (congrArg₂ List.append supOwnB0_09B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 45876759153104685⟩, ⟨false, 45876759153104685⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_09B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_09B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_09B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_09B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_09B0.highPanels) (congrArg₂ List.append supOwnB0_09B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ supOwnB0_09B0.c ⟨⟨false, 2322214537237206851⟩, ⟨false, 2322214537237206851⟩⟩ ⟨⟨false, 1264919593625797829⟩, ⟨false, 1264919593625797829⟩⟩ ⟨⟨false, 1825516326985055⟩, ⟨false, 1825516326985055⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_09B0.highPanels)) = [])))))))))
    supOwnB0_09B0_fin

private theorem supOwnB0_09G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨51, 50⟩ ⟨817, 800⟩ ⟨3, 1⟩ ⟨248237509, 250000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2322214537237206851⟩ supOwnB0_09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_09G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_09B0] at hsc
  cases hsc with
  | head => exact supOwnB0_09B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_09Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_09Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_09_head supOwnB0_09_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_09G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_09G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_10_dbase :
    computeStripDBaseHi supOwnB0_10Strip.rhoLo supOwnB0_10Strip.rhoHi supOwnB0_10Strip.R
      supOwnB0_10Strip.bRhoHiHi supOwnB0_10Strip.bRhoLoHi supOwnB0_10Strip.sRhoLo = some ⟨false, 2323179959117519486⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_10Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10G0_head :
    checkSupportHGroupHeader ⟨409, 400⟩ supOwnB0_10G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10B0_bds :
    computeSubcellBounds ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ ⟨496268703, 500000000⟩ ⟨false, 2323179959117519486⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ supOwnB0_10B0 =
      some (⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩, ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩, ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩, ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_10B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 35680202449975⟩, ⟨false, 26917599947680929⟩), (⟨false, 37990653923275⟩, ⟨false, 26889798459318678⟩), (⟨false, 40292738232645⟩, ⟨false, 26862046359025857⟩), (⟨false, 42586483441803⟩, ⟨false, 26834343543533881⟩), (⟨false, 44871917521637⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_10B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2781250297167519⟩, ⟨false, 70716197199184076⟩), (⟨false, 2845692691026153⟩, ⟨false, 69007774553004278⟩), (⟨false, 2901471719360583⟩, ⟨false, 67364985143580915⟩), (⟨false, 2949347897362222⟩, ⟨false, 65784680538101532⟩), (⟨false, 2990026753109618⟩, ⟨false, 64263815846985338⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_10B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2454195628934052⟩, ⟨false, 10746230700165314⟩), (⟨false, 2329719994506087⟩, ⟨false, 9653025967854169⟩), (⟨false, 2204390674515011⟩, ⟨false, 8675789566739682⟩), (⟨false, 2079964507402705⟩, ⟨false, 7801699150515526⟩), (⟨false, 1957790310172453⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_10B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1210989366788022⟩, ⟨false, 2264417837898393⟩), (⟨false, 1038972571969308⟩, ⟨false, 1847892292696522⟩), (⟨false, 889036856021719⟩, ⟨false, 1509432522651866⟩), (⟨false, 759051553116263⟩, ⟨false, 1234120945007936⟩), (⟨false, 646860287288586⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_10B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 291304788119509⟩, ⟨false, 295123826533061⟩), (⟨false, 218090330225677⟩, ⟨false, 212083474774441⟩), (⟨false, 162973992614084⟩, ⟨false, 152623644229015⟩), (⟨false, 121605893644411⟩, ⟨false, 109983676500877⟩), (⟨false, 90630689944255⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_10B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7743311109496⟩, ⟨false, 4369662693935⟩, ⟨false, 2473784870490⟩, ⟨false, 1404526728278⟩, ⟨false, 799529221868⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_10B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 216945119⟩, ⟨false, 64957885⟩, ⟨false, 19534041⟩, ⟨false, 5897606⟩, ⟨false, 1787133⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_10B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9863809136⟩, ⟨false, 4503510886⟩, ⟨false, 2111120250⟩, ⟨false, 1010513626⟩, ⟨false, 491391197⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c
      ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_10B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7788071122396682⟩, ⟨false, 7327713200534690⟩, ⟨false, 6920184946371828⟩, ⟨false, 6556823208298186⟩, ⟨false, 6230827295338187⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_10B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ ⟨496268703, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ supOwnB0_10B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 35680202449975⟩, ⟨false, 26917599947680929⟩), (⟨false, 37990653923275⟩, ⟨false, 26889798459318678⟩), (⟨false, 40292738232645⟩, ⟨false, 26862046359025857⟩), (⟨false, 42586483441803⟩, ⟨false, 26834343543533881⟩), (⟨false, 44871917521637⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2781250297167519⟩, ⟨false, 70716197199184076⟩), (⟨false, 2845692691026153⟩, ⟨false, 69007774553004278⟩), (⟨false, 2901471719360583⟩, ⟨false, 67364985143580915⟩), (⟨false, 2949347897362222⟩, ⟨false, 65784680538101532⟩), (⟨false, 2990026753109618⟩, ⟨false, 64263815846985338⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2454195628934052⟩, ⟨false, 10746230700165314⟩), (⟨false, 2329719994506087⟩, ⟨false, 9653025967854169⟩), (⟨false, 2204390674515011⟩, ⟨false, 8675789566739682⟩), (⟨false, 2079964507402705⟩, ⟨false, 7801699150515526⟩), (⟨false, 1957790310172453⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1210989366788022⟩, ⟨false, 2264417837898393⟩), (⟨false, 1038972571969308⟩, ⟨false, 1847892292696522⟩), (⟨false, 889036856021719⟩, ⟨false, 1509432522651866⟩), (⟨false, 759051553116263⟩, ⟨false, 1234120945007936⟩), (⟨false, 646860287288586⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 291304788119509⟩, ⟨false, 295123826533061⟩), (⟨false, 218090330225677⟩, ⟨false, 212083474774441⟩), (⟨false, 162973992614084⟩, ⟨false, 152623644229015⟩), (⟨false, 121605893644411⟩, ⟨false, 109983676500877⟩), (⟨false, 90630689944255⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7743311109496⟩, ⟨false, 4369662693935⟩, ⟨false, 2473784870490⟩, ⟨false, 1404526728278⟩, ⟨false, 799529221868⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 216945119⟩, ⟨false, 64957885⟩, ⟨false, 19534041⟩, ⟨false, 5897606⟩, ⟨false, 1787133⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 9863809136⟩, ⟨false, 4503510886⟩, ⟨false, 2111120250⟩, ⟨false, 1010513626⟩, ⟨false, 491391197⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7788071122396682⟩, ⟨false, 7327713200534690⟩, ⟨false, 6920184946371828⟩, ⟨false, 6556823208298186⟩, ⟨false, 6230827295338187⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_10B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ ⟨496268703, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2323179959117519486⟩ ⟨97799, 100000⟩ ⟨1, 1⟩ supOwnB0_10B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_10B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_10B0.lowPanels) (congrArg₂ List.append supOwnB0_10B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 47214973524486363⟩, ⟨false, 47214973524486363⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_10B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_10B0.highPanels) (congrArg₂ List.append supOwnB0_10B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ supOwnB0_10B0.c ⟨⟨false, 2323179959117519486⟩, ⟨false, 2323179959117519486⟩⟩ ⟨⟨false, 1271507716509265523⟩, ⟨false, 1271507716509265523⟩⟩ ⟨⟨false, 1933569385261954⟩, ⟨false, 1933569385261954⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_10B0.highPanels)) = [])))))))))
    supOwnB0_10B0_fin

private theorem supOwnB0_10G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨817, 800⟩ ⟨409, 400⟩ ⟨3, 1⟩ ⟨496268703, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2323179959117519486⟩ supOwnB0_10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_10G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_10B0] at hsc
  cases hsc with
  | head => exact supOwnB0_10B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_10Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_10Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_10_head supOwnB0_10_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_10G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_10G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_11_dbase :
    computeStripDBaseHi supOwnB0_11Strip.rhoLo supOwnB0_11Strip.rhoHi supOwnB0_11Strip.R
      supOwnB0_11Strip.bRhoHiHi supOwnB0_11Strip.bRhoLoHi supOwnB0_11Strip.sRhoLo = some ⟨false, 2324145645016856676⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_11Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11G0_head :
    checkSupportHGroupHeader ⟨819, 800⟩ supOwnB0_11G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11B0_bds :
    computeSubcellBounds ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ ⟨198425001, 200000000⟩ ⟨false, 2324145645016856676⟩ ⟨1221, 1250⟩ ⟨1, 1⟩ supOwnB0_11B0 =
      some (⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩, ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩, ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩, ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_11B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 36649579722830⟩, ⟨false, 26917599947680929⟩), (⟨false, 39022806950662⟩, ⟨false, 26889798459318678⟩), (⟨false, 41387440218596⟩, ⟨false, 26862046359025857⟩), (⟨false, 43743508351549⟩, ⟨false, 26834343543533881⟩), (⟨false, 46091040079134⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_11B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2839396211696306⟩, ⟨false, 70716183274979407⟩), (⟨false, 2905300831320480⟩, ⟨false, 69007761310604502⟩), (⟨false, 2962360821938577⟩, ⟨false, 67364972549601151⟩), (⟨false, 3011351276424039⟩, ⟨false, 65784668560791606⟩), (⟨false, 3052980351310932⟩, ⟨false, 64263804456149735⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_11B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2491249239104471⟩, ⟨false, 10746230700165314⟩), (⟨false, 2364967956244878⟩, ⟨false, 9653025967854169⟩), (⟨false, 2237811600991637⟩, ⟨false, 8675789566739682⟩), (⟨false, 2111563667691429⟩, ⟨false, 7801699150515526⟩), (⟨false, 1987593677957374⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_11B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1224936188270634⟩, ⟨false, 2264417837898393⟩), (⟨false, 1050957979737913⟩, ⟨false, 1847892292696522⟩), (⟨false, 899308315340196⟩, ⟨false, 1509432522651866⟩), (⟨false, 767833672568293⟩, ⟨false, 1234120945007936⟩), (⟨false, 654354196239967⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_11B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 294352667271585⟩, ⟨false, 295123826533061⟩), (⟨false, 220390811729552⟩, ⟨false, 212083474774441⟩), (⟨false, 164706555056037⟩, ⟨false, 152623644229015⟩), (⟨false, 122908398522670⟩, ⟨false, 109983676500877⟩), (⟨false, 91608443002908⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_11B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7800042425932⟩, ⟨false, 4403277887650⟩, ⟨false, 2493724070721⟩, ⟨false, 1416364607840⟩, ⟨false, 806562881212⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_11B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 230129752⟩, ⟨false, 69113004⟩, ⟨false, 20846345⟩, ⟨false, 6312848⟩, ⟨false, 1918748⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_11B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 10286963069⟩, ⟨false, 4684762872⟩, ⟨false, 2192058891⟩, ⟨false, 1048177148⟩, ⟨false, 509580058⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c
      ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_11B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7842438114269792⟩, ⟨false, 7380607562057901⟩, ⟨false, 6971834150975385⟩, ⟨false, 6607367850092226⟩, ⟨false, 6280385876224447⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_11B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ ⟨198425001, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨1221, 1250⟩ ⟨1, 1⟩ supOwnB0_11B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 36649579722830⟩, ⟨false, 26917599947680929⟩), (⟨false, 39022806950662⟩, ⟨false, 26889798459318678⟩), (⟨false, 41387440218596⟩, ⟨false, 26862046359025857⟩), (⟨false, 43743508351549⟩, ⟨false, 26834343543533881⟩), (⟨false, 46091040079134⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2839396211696306⟩, ⟨false, 70716183274979407⟩), (⟨false, 2905300831320480⟩, ⟨false, 69007761310604502⟩), (⟨false, 2962360821938577⟩, ⟨false, 67364972549601151⟩), (⟨false, 3011351276424039⟩, ⟨false, 65784668560791606⟩), (⟨false, 3052980351310932⟩, ⟨false, 64263804456149735⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2491249239104471⟩, ⟨false, 10746230700165314⟩), (⟨false, 2364967956244878⟩, ⟨false, 9653025967854169⟩), (⟨false, 2237811600991637⟩, ⟨false, 8675789566739682⟩), (⟨false, 2111563667691429⟩, ⟨false, 7801699150515526⟩), (⟨false, 1987593677957374⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1224936188270634⟩, ⟨false, 2264417837898393⟩), (⟨false, 1050957979737913⟩, ⟨false, 1847892292696522⟩), (⟨false, 899308315340196⟩, ⟨false, 1509432522651866⟩), (⟨false, 767833672568293⟩, ⟨false, 1234120945007936⟩), (⟨false, 654354196239967⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 294352667271585⟩, ⟨false, 295123826533061⟩), (⟨false, 220390811729552⟩, ⟨false, 212083474774441⟩), (⟨false, 164706555056037⟩, ⟨false, 152623644229015⟩), (⟨false, 122908398522670⟩, ⟨false, 109983676500877⟩), (⟨false, 91608443002908⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7800042425932⟩, ⟨false, 4403277887650⟩, ⟨false, 2493724070721⟩, ⟨false, 1416364607840⟩, ⟨false, 806562881212⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 230129752⟩, ⟨false, 69113004⟩, ⟨false, 20846345⟩, ⟨false, 6312848⟩, ⟨false, 1918748⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 10286963069⟩, ⟨false, 4684762872⟩, ⟨false, 2192058891⟩, ⟨false, 1048177148⟩, ⟨false, 509580058⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7842438114269792⟩, ⟨false, 7380607562057901⟩, ⟨false, 6971834150975385⟩, ⟨false, 6607367850092226⟩, ⟨false, 6280385876224447⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_11B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ ⟨198425001, 200000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2324145645016856676⟩ ⟨1221, 1250⟩ ⟨1, 1⟩ supOwnB0_11B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_11B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_11B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_11B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_11B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_11B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_11B0.lowPanels) (congrArg₂ List.append supOwnB0_11B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 48517176885911869⟩, ⟨false, 48517176885911869⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_11B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_11B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_11B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_11B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_11B0.highPanels) (congrArg₂ List.append supOwnB0_11B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ supOwnB0_11B0.c ⟨⟨false, 2324145645016856676⟩, ⟨false, 2324145645016856676⟩⟩ ⟨⟨false, 1278095839392733221⟩, ⟨false, 1278095839392733221⟩⟩ ⟨⟨false, 2041697065735243⟩, ⟨false, 2041697065735243⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_11B0.highPanels)) = [])))))))))
    supOwnB0_11B0_fin

private theorem supOwnB0_11G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨409, 400⟩ ⟨819, 800⟩ ⟨3, 1⟩ ⟨198425001, 200000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2324145645016856676⟩ supOwnB0_11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_11G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_11B0] at hsc
  cases hsc with
  | head => exact supOwnB0_11B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_11Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_11Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_11_head supOwnB0_11_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_11G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_11G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_12_dbase :
    computeStripDBaseHi supOwnB0_12Strip.rhoLo supOwnB0_12Strip.rhoHi supOwnB0_12Strip.R
      supOwnB0_12Strip.bRhoHiHi supOwnB0_12Strip.bRhoLoHi supOwnB0_12Strip.sRhoLo = some ⟨false, 2325111596088139926⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_12Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12G0_head :
    checkSupportHGroupHeader ⟨41, 40⟩ supOwnB0_12G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12B0_bds :
    computeSubcellBounds ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ ⟨495856417, 500000000⟩ ⟨false, 2325111596088139926⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ supOwnB0_12B0 =
      some (⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩, ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩, ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩, ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_12B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 37594611985994⟩, ⟨false, 26917599947680929⟩), (⟨false, 40029038310937⟩, ⟨false, 26889798459318678⟩), (⟨false, 42454649563090⟩, ⟨false, 26862046359025857⟩), (⟨false, 44871475309527⟩, ⟨false, 26834343543533881⟩), (⟨false, 47279545019520⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_12B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2896364978286078⟩, ⟨false, 70716204885558441⟩), (⟨false, 2963798613209894⟩, ⟨false, 69007781523931608⟩), (⟨false, 3022223811933971⟩, ⟨false, 67364991456016942⟩), (⟨false, 3072431326450839⟩, ⟨false, 65784686244795638⟩), (⟨false, 3115142509979558⟩, ⟨false, 64263820996778169⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_12B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2527707589199652⟩, ⟨false, 10746230700165314⟩), (⟨false, 2399646430139736⟩, ⟨false, 9653025967854169⟩), (⟨false, 2270689483834298⟩, ⟨false, 8675789566739682⟩), (⟨false, 2142646451752114⟩, ⟨false, 7801699150515526⟩), (⟨false, 2016907276953712⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_12B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1238734423124084⟩, ⟨false, 2264417837898393⟩), (⟨false, 1062815010779249⟩, ⟨false, 1847892292696522⟩), (⟨false, 909469145770732⟩, ⟨false, 1509432522651866⟩), (⟨false, 776520665373448⟩, ⟨false, 1234120945007936⟩), (⟨false, 661766459819163⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_12B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 297385301029566⟩, ⟨false, 295123826533061⟩), (⟨false, 222680123711947⟩, ⟨false, 212083474774441⟩), (⟨false, 166430950024151⟩, ⟨false, 152623644229015⟩), (⟨false, 124204940713785⟩, ⟨false, 109983676500877⟩), (⟨false, 92581848861394⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_12B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7857190204029⟩, ⟨false, 4437151211668⟩, ⟨false, 2513823208575⟩, ⟨false, 1428301538861⟩, ⟨false, 813657850644⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_12B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 244061695⟩, ⟨false, 73515791⟩, ⟨false, 22240821⟩, ⟨false, 6755368⟩, ⟨false, 2059422⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_12B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 10748496903⟩, ⟨false, 4881839646⟩, ⟨false, 2279658169⟩, ⟨false, 1088719450⟩, ⟨false, 529053084⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c
      ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_12B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7893157675770067⟩, ⟨false, 7429598010310996⟩, ⟨false, 7019325101586004⟩, ⟨false, 6653501353051827⟩, ⟨false, 6325281435473723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_12B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ ⟨495856417, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ supOwnB0_12B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 37594611985994⟩, ⟨false, 26917599947680929⟩), (⟨false, 40029038310937⟩, ⟨false, 26889798459318678⟩), (⟨false, 42454649563090⟩, ⟨false, 26862046359025857⟩), (⟨false, 44871475309527⟩, ⟨false, 26834343543533881⟩), (⟨false, 47279545019520⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2896364978286078⟩, ⟨false, 70716204885558441⟩), (⟨false, 2963798613209894⟩, ⟨false, 69007781523931608⟩), (⟨false, 3022223811933971⟩, ⟨false, 67364991456016942⟩), (⟨false, 3072431326450839⟩, ⟨false, 65784686244795638⟩), (⟨false, 3115142509979558⟩, ⟨false, 64263820996778169⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2527707589199652⟩, ⟨false, 10746230700165314⟩), (⟨false, 2399646430139736⟩, ⟨false, 9653025967854169⟩), (⟨false, 2270689483834298⟩, ⟨false, 8675789566739682⟩), (⟨false, 2142646451752114⟩, ⟨false, 7801699150515526⟩), (⟨false, 2016907276953712⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1238734423124084⟩, ⟨false, 2264417837898393⟩), (⟨false, 1062815010779249⟩, ⟨false, 1847892292696522⟩), (⟨false, 909469145770732⟩, ⟨false, 1509432522651866⟩), (⟨false, 776520665373448⟩, ⟨false, 1234120945007936⟩), (⟨false, 661766459819163⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 297385301029566⟩, ⟨false, 295123826533061⟩), (⟨false, 222680123711947⟩, ⟨false, 212083474774441⟩), (⟨false, 166430950024151⟩, ⟨false, 152623644229015⟩), (⟨false, 124204940713785⟩, ⟨false, 109983676500877⟩), (⟨false, 92581848861394⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7857190204029⟩, ⟨false, 4437151211668⟩, ⟨false, 2513823208575⟩, ⟨false, 1428301538861⟩, ⟨false, 813657850644⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 244061695⟩, ⟨false, 73515791⟩, ⟨false, 22240821⟩, ⟨false, 6755368⟩, ⟨false, 2059422⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 10748496903⟩, ⟨false, 4881839646⟩, ⟨false, 2279658169⟩, ⟨false, 1088719450⟩, ⟨false, 529053084⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7893157675770067⟩, ⟨false, 7429598010310996⟩, ⟨false, 7019325101586004⟩, ⟨false, 6653501353051827⟩, ⟨false, 6325281435473723⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_12B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ ⟨495856417, 500000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2325111596088139926⟩ ⟨2439, 2500⟩ ⟨1, 1⟩ supOwnB0_12B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_12B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_12B0.lowPanels) (congrArg₂ List.append supOwnB0_12B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 49786194494685966⟩, ⟨false, 49786194494685966⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_12B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_12B0.highPanels) (congrArg₂ List.append supOwnB0_12B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ supOwnB0_12B0.c ⟨⟨false, 2325111596088139926⟩, ⟨false, 2325111596088139926⟩⟩ ⟨⟨false, 1284683962276200920⟩, ⟨false, 1284683962276200920⟩⟩ ⟨⟨false, 2149899323031483⟩, ⟨false, 2149899323031483⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_12B0.highPanels)) = [])))))))))
    supOwnB0_12B0_fin

private theorem supOwnB0_12G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨819, 800⟩ ⟨41, 40⟩ ⟨3, 1⟩ ⟨495856417, 500000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2325111596088139926⟩ supOwnB0_12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_12G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_12B0] at hsc
  cases hsc with
  | head => exact supOwnB0_12B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_12Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_12Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_12_head supOwnB0_12_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_12G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_12G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_13_dbase :
    computeStripDBaseHi supOwnB0_13Strip.rhoLo supOwnB0_13Strip.rhoHi supOwnB0_13Strip.R
      supOwnB0_13Strip.bRhoHiHi supOwnB0_13Strip.bRhoLoHi supOwnB0_13Strip.sRhoLo = some ⟨false, 2326077811178447732⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_13Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13G0_head :
    checkSupportHGroupHeader ⟨821, 800⟩ supOwnB0_13G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13B0_bds :
    computeSubcellBounds ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ ⟨247825223, 250000000⟩ ⟨false, 2326077811178447732⟩ ⟨48721, 50000⟩ ⟨1, 1⟩ supOwnB0_13B0 =
      some (⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩, ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩, ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩, ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_13B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 38517092076061⟩, ⟨false, 26917599947680929⟩), (⟨false, 41011256957534⟩, ⟨false, 26889798459318678⟩), (⟨false, 43496390918817⟩, ⟨false, 26862046359025857⟩), (⟨false, 45972524251418⟩, ⟨false, 26834343543533881⟩), (⟨false, 48439687146669⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_13B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2952263372378424⟩, ⟨false, 70716218809763110⟩), (⟨false, 3021170783335974⟩, ⟨false, 69007794766331384⟩), (⟨false, 3080908115536198⟩, ⟨false, 67365004049996706⟩), (⟨false, 3132280011471360⟩, ⟨false, 65784698222105564⟩), (⟨false, 3176033724783412⟩, ⟨false, 64263832387613772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_13B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2563597863075870⟩, ⟨false, 10746230700165314⟩), (⟨false, 2433781815218078⟩, ⟨false, 9653025967854169⟩), (⟨false, 2303049893145769⟩, ⟨false, 8675789566739682⟩), (⟨false, 2173237623159129⟩, ⟨false, 7801699150515526⟩), (⟨false, 2045754973865601⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_13B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1252389042027447⟩, ⟨false, 2264417837898393⟩), (⟨false, 1074547964810679⟩, ⟨false, 1847892292696522⟩), (⟨false, 919523056512625⟩, ⟨false, 1509432522651866⟩), (⟨false, 785115723922200⟩, ⟨false, 1234120945007936⟩), (⟨false, 669099820203204⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_13B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 300403232059849⟩, ⟨false, 295123826533061⟩), (⟨false, 224958673682431⟩, ⟨false, 212083474774441⟩), (⟨false, 168147482990022⟩, ⟨false, 152623644229015⟩), (⟨false, 125495748873159⟩, ⟨false, 109983676500877⟩), (⟨false, 93551078477883⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_13B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7914757620486⟩, ⟨false, 4471284707662⟩, ⟨false, 2534083595666⟩, ⟨false, 1440338363436⟩, ⟨false, 820814670361⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_13B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 258781989⟩, ⟨false, 78180362⟩, ⟨false, 23722354⟩, ⟨false, 7226860⟩, ⟨false, 2209737⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_13B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 11242406706⟩, ⟨false, 5130880206⟩, ⟨false, 2404278699⟩, ⟨false, 1150889739⟩, ⟨false, 560070631⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c
      ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_13B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7944080503235176⟩, ⟨false, 7478786369035503⟩, ⟨false, 7067010719487014⟩, ⟨false, 6699827669617214⟩, ⟨false, 6370368857403359⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_13B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ ⟨247825223, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨48721, 50000⟩ ⟨1, 1⟩ supOwnB0_13B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 38517092076061⟩, ⟨false, 26917599947680929⟩), (⟨false, 41011256957534⟩, ⟨false, 26889798459318678⟩), (⟨false, 43496390918817⟩, ⟨false, 26862046359025857⟩), (⟨false, 45972524251418⟩, ⟨false, 26834343543533881⟩), (⟨false, 48439687146669⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 2952263372378424⟩, ⟨false, 70716218809763110⟩), (⟨false, 3021170783335974⟩, ⟨false, 69007794766331384⟩), (⟨false, 3080908115536198⟩, ⟨false, 67365004049996706⟩), (⟨false, 3132280011471360⟩, ⟨false, 65784698222105564⟩), (⟨false, 3176033724783412⟩, ⟨false, 64263832387613772⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2563597863075870⟩, ⟨false, 10746230700165314⟩), (⟨false, 2433781815218078⟩, ⟨false, 9653025967854169⟩), (⟨false, 2303049893145769⟩, ⟨false, 8675789566739682⟩), (⟨false, 2173237623159129⟩, ⟨false, 7801699150515526⟩), (⟨false, 2045754973865601⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1252389042027447⟩, ⟨false, 2264417837898393⟩), (⟨false, 1074547964810679⟩, ⟨false, 1847892292696522⟩), (⟨false, 919523056512625⟩, ⟨false, 1509432522651866⟩), (⟨false, 785115723922200⟩, ⟨false, 1234120945007936⟩), (⟨false, 669099820203204⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 300403232059849⟩, ⟨false, 295123826533061⟩), (⟨false, 224958673682431⟩, ⟨false, 212083474774441⟩), (⟨false, 168147482990022⟩, ⟨false, 152623644229015⟩), (⟨false, 125495748873159⟩, ⟨false, 109983676500877⟩), (⟨false, 93551078477883⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7914757620486⟩, ⟨false, 4471284707662⟩, ⟨false, 2534083595666⟩, ⟨false, 1440338363436⟩, ⟨false, 820814670361⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 258781989⟩, ⟨false, 78180362⟩, ⟨false, 23722354⟩, ⟨false, 7226860⟩, ⟨false, 2209737⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 11242406706⟩, ⟨false, 5130880206⟩, ⟨false, 2404278699⟩, ⟨false, 1150889739⟩, ⟨false, 560070631⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7944080503235176⟩, ⟨false, 7478786369035503⟩, ⟨false, 7067010719487014⟩, ⟨false, 6699827669617214⟩, ⟨false, 6370368857403359⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_13B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ ⟨247825223, 250000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2326077811178447732⟩ ⟨48721, 50000⟩ ⟨1, 1⟩ supOwnB0_13B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_13B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_13B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_13B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_13B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_13B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_13B0.lowPanels) (congrArg₂ List.append supOwnB0_13B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 51024503397629680⟩, ⟨false, 51024503397629680⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_13B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_13B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_13B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_13B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_13B0.highPanels) (congrArg₂ List.append supOwnB0_13B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ supOwnB0_13B0.c ⟨⟨false, 2326077811178447732⟩, ⟨false, 2326077811178447732⟩⟩ ⟨⟨false, 1291272085159668618⟩, ⟨false, 1291272085159668618⟩⟩ ⟨⟨false, 2258176238860712⟩, ⟨false, 2258176238860712⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_13B0.highPanels)) = [])))))))))
    supOwnB0_13B0_fin

private theorem supOwnB0_13G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨41, 40⟩ ⟨821, 800⟩ ⟨3, 1⟩ ⟨247825223, 250000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2326077811178447732⟩ supOwnB0_13G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_13G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_13B0] at hsc
  cases hsc with
  | head => exact supOwnB0_13B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_13Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_13Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_13_head supOwnB0_13_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_13G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_13G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_14_dbase :
    computeStripDBaseHi supOwnB0_14Strip.rhoLo supOwnB0_14Strip.rhoHi supOwnB0_14Strip.R
      supOwnB0_14Strip.bRhoHiHi supOwnB0_14Strip.bRhoLoHi supOwnB0_14Strip.sRhoLo = some ⟨false, 2327044291440701596⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_14Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14G0_head :
    checkSupportHGroupHeader ⟨411, 400⟩ supOwnB0_14G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14B0_bds :
    computeSubcellBounds ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ ⟨49544459, 50000000⟩ ⟨false, 2327044291440701596⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ supOwnB0_14B0 =
      some (⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩, ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩, ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩, ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_14B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39418603090893⟩, ⟨false, 26917599947680929⟩), (⟨false, 41971148520210⟩, ⟨false, 26889798459318678⟩), (⟨false, 44514452078530⟩, ⟨false, 26862046359025857⟩), (⟨false, 47048544765373⟩, ⟨false, 26834343543533881⟩), (⟨false, 49573457477723⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_14B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3007162952166399⟩, ⟨false, 70716218809763110⟩), (⟨false, 3077478745326591⟩, ⟨false, 69007794766331384⟩), (⟨false, 3138459175529425⟩, ⟨false, 67365004049996706⟩), (⟨false, 3190922604913580⟩, ⟨false, 65784698222105564⟩), (⟨false, 3235629764027133⟩, ⟨false, 64263832387613772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_14B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2598945681972594⟩, ⟨false, 10746230700165314⟩), (⟨false, 2467399013589054⟩, ⟨false, 9653025967854169⟩), (⟨false, 2334916983210039⟩, ⟨false, 8675789566739682⟩), (⟨false, 2203360476893658⟩, ⟨false, 7801699150515526⟩), (⟨false, 2074159209436788⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_14B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1265904731566471⟩, ⟨false, 2264417837898393⟩), (⟨false, 1086160895435502⟩, ⟨false, 1847892292696522⟩), (⟨false, 929473544145426⟩, ⟨false, 1509432522651866⟩), (⟨false, 793621857355592⟩, ⟨false, 1234120945007936⟩), (⟨false, 676356861952368⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_14B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 303406976275784⟩, ⟨false, 295123826533061⟩), (⟨false, 227226849051189⟩, ⟨false, 212083474774441⟩), (⟨false, 169856444354827⟩, ⟨false, 152623644229015⟩), (⟨false, 126781040374925⟩, ⟨false, 109983676500877⟩), (⟨false, 94516294377093⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_14B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7972747859100⟩, ⟨false, 4505680423381⟩, ⟨false, 2554506548388⟩, ⟨false, 1452475927258⟩, ⟨false, 828033883205⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_14B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 274334112⟩, ⟨false, 83121672⟩, ⟨false, 25296119⟩, ⟨false, 7729119⟩, ⟨false, 2370322⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_14B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 11705774047⟩, ⟨false, 5332252163⟩, ⟨false, 2495343835⟩, ⟨false, 1193700838⟩, ⟨false, 580907910⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c
      ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_14B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7995208336656135⟩, ⟨false, 7528173790724787⟩, ⟨false, 7114891730510974⟩, ⟨false, 6746347222436869⟩, ⟨false, 6415648350943966⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_14B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ ⟨49544459, 50000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ supOwnB0_14B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 39418603090893⟩, ⟨false, 26917599947680929⟩), (⟨false, 41971148520210⟩, ⟨false, 26889798459318678⟩), (⟨false, 44514452078530⟩, ⟨false, 26862046359025857⟩), (⟨false, 47048544765373⟩, ⟨false, 26834343543533881⟩), (⟨false, 49573457477723⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3007162952166399⟩, ⟨false, 70716218809763110⟩), (⟨false, 3077478745326591⟩, ⟨false, 69007794766331384⟩), (⟨false, 3138459175529425⟩, ⟨false, 67365004049996706⟩), (⟨false, 3190922604913580⟩, ⟨false, 65784698222105564⟩), (⟨false, 3235629764027133⟩, ⟨false, 64263832387613772⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2598945681972594⟩, ⟨false, 10746230700165314⟩), (⟨false, 2467399013589054⟩, ⟨false, 9653025967854169⟩), (⟨false, 2334916983210039⟩, ⟨false, 8675789566739682⟩), (⟨false, 2203360476893658⟩, ⟨false, 7801699150515526⟩), (⟨false, 2074159209436788⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1265904731566471⟩, ⟨false, 2264417837898393⟩), (⟨false, 1086160895435502⟩, ⟨false, 1847892292696522⟩), (⟨false, 929473544145426⟩, ⟨false, 1509432522651866⟩), (⟨false, 793621857355592⟩, ⟨false, 1234120945007936⟩), (⟨false, 676356861952368⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 303406976275784⟩, ⟨false, 295123826533061⟩), (⟨false, 227226849051189⟩, ⟨false, 212083474774441⟩), (⟨false, 169856444354827⟩, ⟨false, 152623644229015⟩), (⟨false, 126781040374925⟩, ⟨false, 109983676500877⟩), (⟨false, 94516294377093⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 7972747859100⟩, ⟨false, 4505680423381⟩, ⟨false, 2554506548388⟩, ⟨false, 1452475927258⟩, ⟨false, 828033883205⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 274334112⟩, ⟨false, 83121672⟩, ⟨false, 25296119⟩, ⟨false, 7729119⟩, ⟨false, 2370322⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 11705774047⟩, ⟨false, 5332252163⟩, ⟨false, 2495343835⟩, ⟨false, 1193700838⟩, ⟨false, 580907910⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 7995208336656135⟩, ⟨false, 7528173790724787⟩, ⟨false, 7114891730510974⟩, ⟨false, 6746347222436869⟩, ⟨false, 6415648350943966⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_14B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ ⟨49544459, 50000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2327044291440701596⟩ ⟨97323, 100000⟩ ⟨1, 1⟩ supOwnB0_14B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_14B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_14B0.lowPanels) (congrArg₂ List.append supOwnB0_14B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 52234287157387845⟩, ⟨false, 52234287157387845⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_14B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_14B0.highPanels) (congrArg₂ List.append supOwnB0_14B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ supOwnB0_14B0.c ⟨⟨false, 2327044291440701596⟩, ⟨false, 2327044291440701596⟩⟩ ⟨⟨false, 1297860208043136312⟩, ⟨false, 1297860208043136312⟩⟩ ⟨⟨false, 2366527767882047⟩, ⟨false, 2366527767882047⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_14B0.highPanels)) = [])))))))))
    supOwnB0_14B0_fin

private theorem supOwnB0_14G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨821, 800⟩ ⟨411, 400⟩ ⟨3, 1⟩ ⟨49544459, 50000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2327044291440701596⟩ supOwnB0_14G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_14G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_14B0] at hsc
  cases hsc with
  | head => exact supOwnB0_14B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_14Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_14Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_14_head supOwnB0_14_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_14G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_14G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem supOwnB0_15_dbase :
    computeStripDBaseHi supOwnB0_15Strip.rhoLo supOwnB0_15Strip.rhoHi supOwnB0_15Strip.R
      supOwnB0_15Strip.bRhoHiHi supOwnB0_15Strip.bRhoLoHi supOwnB0_15Strip.sRhoLo = some ⟨false, 2328011035721980015⟩ := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_15Strip = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15G0_head :
    checkSupportHGroupHeader ⟨823, 800⟩ supOwnB0_15G0 = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15B0_bds :
    computeSubcellBounds ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ ⟨990477697, 1000000000⟩ ⟨false, 2328011035721980015⟩ ⟨19441, 20000⟩ ⟨1, 1⟩ supOwnB0_15B0 =
      some (⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩, ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩, ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩, ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_15B0.lowPanels = [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 40300553034461⟩, ⟨false, 26917599947680929⟩), (⟨false, 42910212193901⟩, ⟨false, 26889798459318678⟩), (⟨false, 45510423100003⟩, ⟨false, 26862046359025857⟩), (⟨false, 48101217444935⟩, ⟨false, 26834343543533881⟩), (⟨false, 50682626816062⟩, ⟨false, 26806689909806747⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_15B0.lowPanels = [some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3061105729406544⟩, ⟨false, 70716218809763110⟩), (⟨false, 3132803193786402⟩, ⟨false, 69007794766331384⟩), (⟨false, 3195002793596705⟩, ⟨false, 67365004049996706⟩), (⟨false, 3248536485861946⟩, ⟨false, 65784698222105564⟩), (⟨false, 3294177965855936⟩, ⟨false, 64263832387613772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_15B0.lowPanels = [some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2633775338340264⟩, ⟨false, 10746230700165314⟩), (⟨false, 2500521638685675⟩, ⟨false, 9653025967854169⟩), (⟨false, 2366313560630719⟩, ⟨false, 8675789566739682⟩), (⟨false, 2233037006923404⟩, ⟨false, 7801699150515526⟩), (⟨false, 2102141140276300⟩, ⟨false, 7019406626460953⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low3 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_15B0.lowPanels = [some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1279285946013535⟩, ⟨false, 2264417837898393⟩), (⟨false, 1097657654818372⟩, ⟨false, 1847892292696522⟩), (⟨false, 939323931068598⟩, ⟨false, 1509432522651866⟩), (⟨false, 802041924562375⟩, ⟨false, 1234120945007936⟩), (⟨false, 683540040279182⟩, ⟨false, 1009947074653269⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_low4 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_15B0.lowPanels = [some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 306397030651563⟩, ⟨false, 295123826533061⟩), (⟨false, 229485023004258⟩, ⟨false, 212083474774441⟩), (⟨false, 171558113858080⟩, ⟨false, 152623644229015⟩), (⟨false, 128061024614939⟩, ⟨false, 109983676500877⟩), (⟨false, 95477653121602⟩, ⟨false, 79360641338620⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_15B0.highPanels = [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8031164175904⟩, ⟨false, 4540340450109⟩, ⟨false, 2575093409476⟩, ⟨false, 1464715092014⟩, ⟨false, 835316041783⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_15B0.highPanels = [some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 290764197⟩, ⟨false, 88355580⟩, ⟨false, 26967595⟩, ⟨false, 8264049⟩, ⟨false, 2541837⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high2 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_15B0.highPanels = [some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 12205363243⟩, ⟨false, 5548841456⟩, ⟨false, 2592952801⟩, ⟨false, 1239407193⟩, ⟨false, 603068303⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_high3 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c
      ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_15B0.highPanels = [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8046542980265685⟩, ⟨false, 7577761453613037⟩, ⟨false, 7162968854516832⟩, ⟨false, 6793060403081746⟩, ⟨false, 6461120074644879⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supOwnB0_15B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ ⟨990477697, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨19441, 20000⟩ ⟨1, 1⟩ supOwnB0_15B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1, 40⟩, [(⟨false, 40300553034461⟩, ⟨false, 26917599947680929⟩), (⟨false, 42910212193901⟩, ⟨false, 26889798459318678⟩), (⟨false, 45510423100003⟩, ⟨false, 26862046359025857⟩), (⟨false, 48101217444935⟩, ⟨false, 26834343543533881⟩), (⟨false, 50682626816062⟩, ⟨false, 26806689909806747⟩)]⟩,
      some ⟨⟨1, 40⟩, ⟨1, 8⟩, [(⟨false, 3061105729406544⟩, ⟨false, 70716218809763110⟩), (⟨false, 3132803193786402⟩, ⟨false, 69007794766331384⟩), (⟨false, 3195002793596705⟩, ⟨false, 67365004049996706⟩), (⟨false, 3248536485861946⟩, ⟨false, 65784698222105564⟩), (⟨false, 3294177965855936⟩, ⟨false, 64263832387613772⟩)]⟩,
      some ⟨⟨1, 8⟩, ⟨11, 60⟩, [(⟨false, 2633775338340264⟩, ⟨false, 10746230700165314⟩), (⟨false, 2500521638685675⟩, ⟨false, 9653025967854169⟩), (⟨false, 2366313560630719⟩, ⟨false, 8675789566739682⟩), (⟨false, 2233037006923404⟩, ⟨false, 7801699150515526⟩), (⟨false, 2102141140276300⟩, ⟨false, 7019406626460953⟩)]⟩,
      some ⟨⟨11, 60⟩, ⟨29, 120⟩, [(⟨false, 1279285946013535⟩, ⟨false, 2264417837898393⟩), (⟨false, 1097657654818372⟩, ⟨false, 1847892292696522⟩), (⟨false, 939323931068598⟩, ⟨false, 1509432522651866⟩), (⟨false, 802041924562375⟩, ⟨false, 1234120945007936⟩), (⟨false, 683540040279182⟩, ⟨false, 1009947074653269⟩)]⟩,
      some ⟨⟨29, 120⟩, ⟨3, 10⟩, [(⟨false, 306397030651563⟩, ⟨false, 295123826533061⟩), (⟨false, 229485023004258⟩, ⟨false, 212083474774441⟩), (⟨false, 171558113858080⟩, ⟨false, 152623644229015⟩), (⟨false, 128061024614939⟩, ⟨false, 109983676500877⟩), (⟨false, 95477653121602⟩, ⟨false, 79360641338620⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨61, 150⟩, [⟨false, 8031164175904⟩, ⟨false, 4540340450109⟩, ⟨false, 2575093409476⟩, ⟨false, 1464715092014⟩, ⟨false, 835316041783⟩]⟩,
      some ⟨⟨61, 150⟩, ⟨77, 150⟩, [⟨false, 290764197⟩, ⟨false, 88355580⟩, ⟨false, 26967595⟩, ⟨false, 8264049⟩, ⟨false, 2541837⟩]⟩,
      some ⟨⟨77, 150⟩, ⟨31, 50⟩, [⟨false, 12205363243⟩, ⟨false, 5548841456⟩, ⟨false, 2592952801⟩, ⟨false, 1239407193⟩, ⟨false, 603068303⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 8046542980265685⟩, ⟨false, 7577761453613037⟩, ⟨false, 7162968854516832⟩, ⟨false, 6793060403081746⟩, ⟨false, 6461120074644879⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supOwnB0_15B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ ⟨990477697, 1000000000⟩
      ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2328011035721980015⟩ ⟨19441, 20000⟩ ⟨1, 1⟩ supOwnB0_15B0 = true :=
  checkSupportSubcellSpec_of_chunks supOwnB0_15B0_bds supOwnCap15To19_a0_eq supOwnCap15To19_endN_eq supOwnCap15To19_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_15B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_15B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_15B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low2 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_15B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low3 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 supOwnB0_15B0.lowPanels) (congrArg₂ List.append supOwnB0_15B0_low4 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 53417484777748306⟩, ⟨false, 53417484777748306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 5 supOwnB0_15B0.lowPanels)) = [])))))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supOwnB0_15B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supOwnB0_15B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high1 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supOwnB0_15B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high2 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 supOwnB0_15B0.highPanels) (congrArg₂ List.append supOwnB0_15B0_high3 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ supOwnB0_15B0.c ⟨⟨false, 2328011035721980015⟩, ⟨false, 2328011035721980015⟩⟩ ⟨⟨false, 1304448330926604010⟩, ⟨false, 1304448330926604010⟩⟩ ⟨⟨false, 2474953991732514⟩, ⟨false, 2474953991732514⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 4 supOwnB0_15B0.highPanels)) = [])))))))))
    supOwnB0_15B0_fin

private theorem supOwnB0_15G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨411, 400⟩ ⟨823, 800⟩ ⟨3, 1⟩ ⟨990477697, 1000000000⟩ ⟨1, 1024⟩ ⟨417, 1000⟩ ⟨false, 2328011035721980015⟩ supOwnB0_15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supOwnB0_15G0_head ?_
  intro sc hsc
  change sc ∈ [supOwnB0_15B0] at hsc
  cases hsc with
  | head => exact supOwnB0_15B0_ok
  | tail _ hsc => nomatch hsc

theorem supOwnB0_15Strip_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨417, 1000⟩ supOwnB0_15Strip = true := by
  refine checkSupportStripSpec_of_hGroups supOwnB0_15_head supOwnB0_15_dbase ?_
  intro grp hgrp
  change grp ∈ [supOwnB0_15G0] at hgrp
  cases hgrp with
  | head => exact supOwnB0_15G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen.Data.Finite15To19
