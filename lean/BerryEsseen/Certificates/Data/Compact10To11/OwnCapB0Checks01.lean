module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Data

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011B0Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip15_dbase :
    computeStripDBaseHi ownCap1011B0Strip15.rhoLo ownCap1011B0Strip15.rhoHi ownCap1011B0Strip15.R
      ownCap1011B0Strip15.bRhoHiHi ownCap1011B0Strip15.bRhoLoHi ownCap1011B0Strip15.sRhoLo = some ⟨false, 2325111594946747637⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip15_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip15 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S15G0_head :
    checkSupportHGroupHeader ⟨41, 40⟩ ownCap1011B0S15G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S15G0B0_bds :
    computeSubcellBounds ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨991712834009, 1000000000000⟩ ⟨false, 2325111594946747637⟩
      ⟨40, 41⟩ ⟨1, 1⟩ ownCap1011B0S15G0B0 =
      some (⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩, ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩, ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩, ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S15G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1502469569234869⟩, ⟨false, 94376189743175823⟩), (⟨false, 1606337012628942⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S15G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5088583120197266⟩, ⟨false, 34165297818867432⟩), (⟨false, 4948066894050617⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S15G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2633153076682486⟩, ⟨false, 4585195693079915⟩), (⟨false, 2138162362998436⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 134991678854702⟩, ⟨false, 74156214663726⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 336636950860484⟩, ⟨false, 217964640967255⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1525189608320989⟩, ⟨false, 1209686179303786⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3265771311236348⟩, ⟨false, 2904362099853702⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4300874061527772⟩, ⟨false, 4104884713762464⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2712267829678761⟩, ⟨false, 2685235570902207⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c
      ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S15G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138578115932938⟩, ⟨false, 138569797501158⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S15G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨991712834009, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨40, 41⟩ ⟨1, 1⟩ ownCap1011B0S15G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1502469569234869⟩, ⟨false, 94376189743175823⟩), (⟨false, 1606337012628942⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5088583120197266⟩, ⟨false, 34165297818867432⟩), (⟨false, 4948066894050617⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2633153076682486⟩, ⟨false, 4585195693079915⟩), (⟨false, 2138162362998436⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 134991678854702⟩, ⟨false, 74156214663726⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 336636950860484⟩, ⟨false, 217964640967255⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1525189608320989⟩, ⟨false, 1209686179303786⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3265771311236348⟩, ⟨false, 2904362099853702⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4300874061527772⟩, ⟨false, 4104884713762464⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2712267829678761⟩, ⟨false, 2685235570902207⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138578115932938⟩, ⟨false, 138569797501158⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S15G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨991712834009, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2325111594946747637⟩ ⟨40, 41⟩ ⟨1, 1⟩ ownCap1011B0S15G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S15G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S15G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S15G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S15G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 49786194488066604⟩, ⟨false, 49786194488066604⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S15G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S15G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S15G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ownCap1011B0S15G0B0.c ⟨⟨false, 2325111594946747637⟩, ⟨false, 2325111594946747637⟩⟩ ⟨⟨false, 1265022533045852011⟩, ⟨false, 1265022533045852011⟩⟩ ⟨⟨false, 2149899322459800⟩, ⟨false, 2149899322459800⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S15G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S15G0B0_fin

private theorem ownCap1011B0S15G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨819, 800⟩ ⟨41, 40⟩ ⟨23, 10⟩ ⟨991712834009, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2325111594946747637⟩ ownCap1011B0S15G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S15G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S15G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S15G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip15_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip15 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip15_head ownCap1011B0Strip15_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S15G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S15G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip16_dbase :
    computeStripDBaseHi ownCap1011B0Strip16.rhoLo ownCap1011B0Strip16.rhoHi ownCap1011B0Strip16.R
      ownCap1011B0Strip16.bRhoHiHi ownCap1011B0Strip16.bRhoLoHi ownCap1011B0Strip16.sRhoLo = some ⟨false, 2326077810449801341⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip16_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip16 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S16G0_head :
    checkSupportHGroupHeader ⟨821, 800⟩ ownCap1011B0S16G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S16G0B0_bds :
    computeSubcellBounds ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ⟨991300892367, 1000000000000⟩ ⟨false, 2326077810449801341⟩
      ⟨800, 821⟩ ⟨1, 1⟩ ownCap1011B0S16G0B0 =
      some (⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩, ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩, ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩, ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S16G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1533574137219453⟩, ⟨false, 94376189743175823⟩), (⟨false, 1639650308708523⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S16G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5159239088653173⟩, ⟨false, 34165297818867432⟩), (⟨false, 5017212886924540⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S16G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2659019020308883⟩, ⟨false, 4585195693079915⟩), (⟨false, 2159261724981199⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 135759305266321⟩, ⟨false, 74603803941979⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 343600926330698⟩, ⟨false, 222631491889046⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1540917784540752⟩, ⟨false, 1223337997029066⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3287702262079203⟩, ⟨false, 2925747394079508⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4318090942453679⟩, ⟨false, 4122909827758025⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2716937567003918⟩, ⟨false, 2690309889030162⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c
      ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S16G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138593948164333⟩, ⟨false, 138587211642413⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S16G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ⟨991300892367, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 821⟩ ⟨1, 1⟩ ownCap1011B0S16G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1533574137219453⟩, ⟨false, 94376189743175823⟩), (⟨false, 1639650308708523⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5159239088653173⟩, ⟨false, 34165297818867432⟩), (⟨false, 5017212886924540⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2659019020308883⟩, ⟨false, 4585195693079915⟩), (⟨false, 2159261724981199⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 135759305266321⟩, ⟨false, 74603803941979⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 343600926330698⟩, ⟨false, 222631491889046⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1540917784540752⟩, ⟨false, 1223337997029066⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3287702262079203⟩, ⟨false, 2925747394079508⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4318090942453679⟩, ⟨false, 4122909827758025⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2716937567003918⟩, ⟨false, 2690309889030162⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138593948164333⟩, ⟨false, 138587211642413⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S16G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ⟨991300892367, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2326077810449801341⟩ ⟨800, 821⟩ ⟨1, 1⟩ ownCap1011B0S16G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S16G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S16G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S16G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S16G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 51024503134366716⟩, ⟨false, 51024503134366716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S16G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S16G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S16G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ownCap1011B0S16G0B0.c ⟨⟨false, 2326077810449801341⟩, ⟨false, 2326077810449801341⟩⟩ ⟨⟨false, 1270627584467802263⟩, ⟨false, 1270627584467802263⟩⟩ ⟨⟨false, 2258176215558411⟩, ⟨false, 2258176215558411⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S16G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S16G0B0_fin

private theorem ownCap1011B0S16G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨41, 40⟩ ⟨821, 800⟩ ⟨23, 10⟩ ⟨991300892367, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2326077810449801341⟩ ownCap1011B0S16G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S16G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S16G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S16G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip16_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip16 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip16_head ownCap1011B0Strip16_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S16G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S16G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip17_dbase :
    computeStripDBaseHi ownCap1011B0Strip17.rhoLo ownCap1011B0Strip17.rhoHi ownCap1011B0Strip17.R
      ownCap1011B0Strip17.bRhoHiHi ownCap1011B0Strip17.bRhoLoHi ownCap1011B0Strip17.sRhoLo = some ⟨false, 2326561017406764899⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip17_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip17 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S17G0_head :
    checkSupportHGroupHeader ⟨1643, 1600⟩ ownCap1011B0S17G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S17G0B0_bds :
    computeSubcellBounds ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ⟨991095007593, 1000000000000⟩ ⟨false, 2326561017406764899⟩
      ⟨1600, 1643⟩ ⟨1, 1⟩ ownCap1011B0S17G0B0 =
      some (⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩, ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩, ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩, ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S17G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1548752858480527⟩, ⟨false, 94376189743175823⟩), (⟨false, 1655902594081812⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S17G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5193151799368822⟩, ⟨false, 34165297818867432⟩), (⟨false, 5050404293231685⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S17G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2671871896250516⟩, ⟨false, 4585195693079915⟩), (⟨false, 2169745259963478⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136144888736026⟩, ⟨false, 74828663257832⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 347162046313878⟩, ⟨false, 225017496351612⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1548821183164053⟩, ⟨false, 1230203051270313⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3298690889093264⟩, ⟨false, 2936467830311037⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4326692095987314⟩, ⟨false, 4131917383574556⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2719257477625505⟩, ⟨false, 2692831116524934⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c
      ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S17G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S17G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ⟨991095007593, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨1600, 1643⟩ ⟨1, 1⟩ ownCap1011B0S17G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1548752858480527⟩, ⟨false, 94376189743175823⟩), (⟨false, 1655902594081812⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5193151799368822⟩, ⟨false, 34165297818867432⟩), (⟨false, 5050404293231685⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2671871896250516⟩, ⟨false, 4585195693079915⟩), (⟨false, 2169745259963478⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136144888736026⟩, ⟨false, 74828663257832⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 347162046313878⟩, ⟨false, 225017496351612⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1548821183164053⟩, ⟨false, 1230203051270313⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3298690889093264⟩, ⟨false, 2936467830311037⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4326692095987314⟩, ⟨false, 4131917383574556⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2719257477625505⟩, ⟨false, 2692831116524934⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S17G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ⟨991095007593, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2326561017406764899⟩ ⟨1600, 1643⟩ ⟨1, 1⟩ ownCap1011B0S17G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S17G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S17G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S17G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S17G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 51632834239448221⟩, ⟨false, 51632834239448221⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S17G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S17G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S17G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ownCap1011B0S17G0B0.c ⟨⟨false, 2326561017406764899⟩, ⟨false, 2326561017406764899⟩⟩ ⟨⟨false, 1273430110178777388⟩, ⟨false, 1273430110178777388⟩⟩ ⟨⟨false, 2312342653810973⟩, ⟨false, 2312342653810973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S17G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S17G0B0_fin

private theorem ownCap1011B0S17G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨821, 800⟩ ⟨1643, 1600⟩ ⟨23, 10⟩ ⟨991095007593, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2326561017406764899⟩ ownCap1011B0S17G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S17G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S17G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S17G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip17_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip17 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip17_head ownCap1011B0Strip17_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S17G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S17G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip18_dbase :
    computeStripDBaseHi ownCap1011B0Strip18.rhoLo ownCap1011B0Strip18.rhoHi ownCap1011B0Strip18.R
      ownCap1011B0Strip18.bRhoHiHi ownCap1011B0Strip18.bRhoLoHi ownCap1011B0Strip18.sRhoLo = some ⟨false, 2327044290483776747⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip18_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip18 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S18G0_head :
    checkSupportHGroupHeader ⟨411, 400⟩ ownCap1011B0S18G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S18G0B0_bds :
    computeSubcellBounds ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨990889180169, 1000000000000⟩ ⟨false, 2327044290483776747⟩
      ⟨400, 411⟩ ⟨1, 1⟩ ownCap1011B0S18G0B0 =
      some (⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩, ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩, ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩, ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S18G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1563940449791076⟩, ⟨false, 94376189743175823⟩), (⟨false, 1672159960425854⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S18G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5227764473046026⟩, ⟨false, 34165297818867432⟩), (⟨false, 5084283898919075⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S18G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2684672429705881⟩, ⟨false, 4585195693079915⟩), (⟨false, 2180185571848256⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136531658816365⟩, ⟨false, 75054235917162⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 350777611632998⟩, ⟨false, 227439759841908⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1556750820328405⟩, ⟨false, 1237094254154411⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3309694877414522⟩, ⟨false, 2947206726937774⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4335288299121822⟩, ⟨false, 4140921500311159⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2721567393428094⟩, ⟨false, 2695341694351041⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c
      ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S18G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S18G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨990889180169, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 411⟩ ⟨1, 1⟩ ownCap1011B0S18G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1563940449791076⟩, ⟨false, 94376189743175823⟩), (⟨false, 1672159960425854⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5227764473046026⟩, ⟨false, 34165297818867432⟩), (⟨false, 5084283898919075⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2684672429705881⟩, ⟨false, 4585195693079915⟩), (⟨false, 2180185571848256⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136531658816365⟩, ⟨false, 75054235917162⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 350777611632998⟩, ⟨false, 227439759841908⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1556750820328405⟩, ⟨false, 1237094254154411⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3309694877414522⟩, ⟨false, 2947206726937774⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4335288299121822⟩, ⟨false, 4140921500311159⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2721567393428094⟩, ⟨false, 2695341694351041⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S18G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨990889180169, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327044290483776747⟩ ⟨400, 411⟩ ⟨1, 1⟩ ownCap1011B0S18G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S18G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S18G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S18G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S18G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 52234287039014718⟩, ⟨false, 52234287039014718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S18G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S18G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S18G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ownCap1011B0S18G0B0.c ⟨⟨false, 2327044290483776747⟩, ⟨false, 2327044290483776747⟩⟩ ⟨⟨false, 1276232635889752512⟩, ⟨false, 1276232635889752512⟩⟩ ⟨⟨false, 2366527757156016⟩, ⟨false, 2366527757156016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S18G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S18G0B0_fin

private theorem ownCap1011B0S18G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨1643, 1600⟩ ⟨411, 400⟩ ⟨23, 10⟩ ⟨990889180169, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327044290483776747⟩ ownCap1011B0S18G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S18G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S18G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S18G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip18_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip18 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip18_head ownCap1011B0Strip18_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S18G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S18G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip19_dbase :
    computeStripDBaseHi ownCap1011B0Strip19.rhoLo ownCap1011B0Strip19.rhoHi ownCap1011B0Strip19.R
      ownCap1011B0Strip19.bRhoHiHi ownCap1011B0Strip19.bRhoLoHi ownCap1011B0Strip19.sRhoLo = some ⟨false, 2327527629664695983⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip19_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip19 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S19G0_head :
    checkSupportHGroupHeader ⟨329, 320⟩ ownCap1011B0S19G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S19G0B0_bds :
    computeSubcellBounds ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ⟨990683410081, 1000000000000⟩ ⟨false, 2327527629664695983⟩
      ⟨320, 329⟩ ⟨1, 1⟩ ownCap1011B0S19G0B0 =
      some (⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩, ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩, ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩, ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S19G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1578986313439935⟩, ⟨false, 94376189743175823⟩), (⟨false, 1688265437179742⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S19G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5262158408532118⟩, ⟨false, 34165297818867432⟩), (⟨false, 5117948031640211⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S19G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2697421388569640⟩, ⟨false, 4585195693079915⟩), (⟨false, 2190583297017875⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136919620440039⟩, ⟨false, 75280524635631⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 354448924729001⟩, ⟨false, 229899216896586⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1564706716929076⟩, ⟨false, 1244011641905681⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3320714171859419⟩, ⟨false, 2957964034249774⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4343879482504571⟩, ⟨false, 4149922099189575⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2723867297456261⟩, ⟨false, 2697841601204292⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c
      ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S19G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S19G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ⟨990683410081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨320, 329⟩ ⟨1, 1⟩ ownCap1011B0S19G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1578986313439935⟩, ⟨false, 94376189743175823⟩), (⟨false, 1688265437179742⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5262158408532118⟩, ⟨false, 34165297818867432⟩), (⟨false, 5117948031640211⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2697421388569640⟩, ⟨false, 4585195693079915⟩), (⟨false, 2190583297017875⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 136919620440039⟩, ⟨false, 75280524635631⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 354448924729001⟩, ⟨false, 229899216896586⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1564706716929076⟩, ⟨false, 1244011641905681⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3320714171859419⟩, ⟨false, 2957964034249774⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4343879482504571⟩, ⟨false, 4149922099189575⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2723867297456261⟩, ⟨false, 2697841601204292⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S19G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ⟨990683410081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327527629664695983⟩ ⟨320, 329⟩ ⟨1, 1⟩ ownCap1011B0S19G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S19G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S19G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S19G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S19G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 52829096494032784⟩, ⟨false, 52829096494032784⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S19G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S19G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S19G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ownCap1011B0S19G0B0.c ⟨⟨false, 2327527629664695983⟩, ⟨false, 2327527629664695983⟩⟩ ⟨⟨false, 1279035161600727641⟩, ⟨false, 1279035161600727641⟩⟩ ⟨⟨false, 2420731528750125⟩, ⟨false, 2420731528750125⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S19G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S19G0B0_fin

private theorem ownCap1011B0S19G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨411, 400⟩ ⟨329, 320⟩ ⟨23, 10⟩ ⟨990683410081, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2327527629664695983⟩ ownCap1011B0S19G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S19G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S19G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S19G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip19_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip19 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip19_head ownCap1011B0Strip19_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S19G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S19G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip20_dbase :
    computeStripDBaseHi ownCap1011B0Strip20.rhoLo ownCap1011B0Strip20.rhoHi ownCap1011B0Strip20.R
      ownCap1011B0Strip20.bRhoHiHi ownCap1011B0Strip20.bRhoLoHi ownCap1011B0Strip20.sRhoLo = some ⟨false, 2328011034935687549⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip20_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip20 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S20G0_head :
    checkSupportHGroupHeader ⟨823, 800⟩ ownCap1011B0S20G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S20G0B0_bds :
    computeSubcellBounds ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ⟨990477697317, 1000000000000⟩ ⟨false, 2328011034935687549⟩
      ⟨800, 823⟩ ⟨1, 1⟩ ownCap1011B0S20G0B0 =
      some (⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩, ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩, ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩, ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S20G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1593894515106162⟩, ⟨false, 94376189743175823⟩), (⟨false, 1704223386578819⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S20G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5296338053042593⟩, ⟨false, 34165297818867432⟩), (⟨false, 5151401098389006⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S20G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2710119522860163⟩, ⟨false, 4585195693079915⟩), (⟨false, 2200939056972934⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 137308778622437⟩, ⟨false, 75507532164825⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 358177316149730⟩, ⟨false, 232396826399489⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1572688893035646⟩, ⟨false, 1250955249976382⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3331748717066449⟩, ⟨false, 2968739702292665⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4352465576860021⟩, ⟨false, 4158919101480438⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2726157172889726⟩, ⟨false, 2700330815937402⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c
      ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S20G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S20G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ⟨990477697317, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 823⟩ ⟨1, 1⟩ ownCap1011B0S20G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1593894515106162⟩, ⟨false, 94376189743175823⟩), (⟨false, 1704223386578819⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5296338053042593⟩, ⟨false, 34165297818867432⟩), (⟨false, 5151401098389006⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2710119522860163⟩, ⟨false, 4585195693079915⟩), (⟨false, 2200939056972934⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 137308778622437⟩, ⟨false, 75507532164825⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 358177316149730⟩, ⟨false, 232396826399489⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1572688893035646⟩, ⟨false, 1250955249976382⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3331748717066449⟩, ⟨false, 2968739702292665⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4352465576860021⟩, ⟨false, 4158919101480438⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2726157172889726⟩, ⟨false, 2700330815937402⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S20G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ⟨990477697317, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328011034935687549⟩ ⟨800, 823⟩ ⟨1, 1⟩ ownCap1011B0S20G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S20G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S20G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S20G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S20G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 53417484560719434⟩, ⟨false, 53417484560719434⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S20G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S20G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S20G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ownCap1011B0S20G0B0.c ⟨⟨false, 2328011034935687549⟩, ⟨false, 2328011034935687549⟩⟩ ⟨⟨false, 1281837687311702765⟩, ⟨false, 1281837687311702765⟩⟩ ⟨⟨false, 2474953971621628⟩, ⟨false, 2474953971621628⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S20G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S20G0B0_fin

private theorem ownCap1011B0S20G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨329, 320⟩ ⟨823, 800⟩ ⟨23, 10⟩ ⟨990477697317, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328011034935687549⟩ ownCap1011B0S20G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S20G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S20G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S20G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip20_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip20 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip20_head ownCap1011B0Strip20_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S20G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S20G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip21_dbase :
    computeStripDBaseHi ownCap1011B0Strip21.rhoLo ownCap1011B0Strip21.rhoHi ownCap1011B0Strip21.R
      ownCap1011B0Strip21.bRhoHiHi ownCap1011B0Strip21.bRhoLoHi ownCap1011B0Strip21.sRhoLo = some ⟨false, 2328494506284069308⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip21_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip21 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S21G0_head :
    checkSupportHGroupHeader ⟨1647, 1600⟩ ownCap1011B0S21G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S21G0B0_bds :
    computeSubcellBounds ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ⟨495136020933, 500000000000⟩ ⟨false, 2328494506284069308⟩
      ⟨1600, 1647⟩ ⟨1, 1⟩ ownCap1011B0S21G0B0 =
      some (⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩, ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩, ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩, ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S21G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1608668937955249⟩, ⟨false, 94376189743175823⟩), (⟨false, 1720037966226384⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S21G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5330219301056756⟩, ⟨false, 34165297818867432⟩), (⟨false, 5184568005542436⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S21G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2722767565312972⟩, ⟨false, 4585195693079915⟩), (⟨false, 2211253458828258⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 137699138460526⟩, ⟨false, 75735261291839⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 361964144906781⟩, ⟨false, 234933572012240⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1580697368488375⟩, ⟨false, 1257925113607174⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3342798457470781⟩, ⟨false, 2979533680842826⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4361046512970116⟩, ⟨false, 4167912428482994⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2728437003037844⟩, ⟨false, 2702809317554050⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c
      ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S21G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S21G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ⟨495136020933, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨1600, 1647⟩ ⟨1, 1⟩ ownCap1011B0S21G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1608668937955249⟩, ⟨false, 94376189743175823⟩), (⟨false, 1720037966226384⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5330219301056756⟩, ⟨false, 34165297818867432⟩), (⟨false, 5184568005542436⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2722767565312972⟩, ⟨false, 4585195693079915⟩), (⟨false, 2211253458828258⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 137699138460526⟩, ⟨false, 75735261291839⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 361964144906781⟩, ⟨false, 234933572012240⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1580697368488375⟩, ⟨false, 1257925113607174⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3342798457470781⟩, ⟨false, 2979533680842826⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4361046512970116⟩, ⟨false, 4167912428482994⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2728437003037844⟩, ⟨false, 2702809317554050⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S21G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ⟨495136020933, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328494506284069308⟩ ⟨1600, 1647⟩ ⟨1, 1⟩ ownCap1011B0S21G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S21G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S21G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S21G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S21G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 53999661176229988⟩, ⟨false, 53999661176229988⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S21G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S21G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S21G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ownCap1011B0S21G0B0.c ⟨⟨false, 2328494506284069308⟩, ⟨false, 2328494506284069308⟩⟩ ⟨⟨false, 1284640213022677889⟩, ⟨false, 1284640213022677889⟩⟩ ⟨⟨false, 2529195088734164⟩, ⟨false, 2529195088734164⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S21G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S21G0B0_fin

private theorem ownCap1011B0S21G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨823, 800⟩ ⟨1647, 1600⟩ ⟨23, 10⟩ ⟨495136020933, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328494506284069308⟩ ownCap1011B0S21G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S21G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S21G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S21G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip21_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip21 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip21_head ownCap1011B0Strip21_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S21G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S21G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip22_dbase :
    computeStripDBaseHi ownCap1011B0Strip22.rhoLo ownCap1011B0Strip22.rhoHi ownCap1011B0Strip22.R
      ownCap1011B0Strip22.bRhoHiHi ownCap1011B0Strip22.bRhoLoHi ownCap1011B0Strip22.sRhoLo = some ⟨false, 2328978043696006204⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip22_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip22 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S22G0_head :
    checkSupportHGroupHeader ⟨103, 100⟩ ownCap1011B0S22G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S22G0B0_bds :
    computeSubcellBounds ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨247516610929, 250000000000⟩ ⟨false, 2328978043696006204⟩
      ⟨100, 103⟩ ⟨1, 1⟩ ownCap1011B0S22G0B0 =
      some (⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩, ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩, ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩, ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S22G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1623313272783454⟩, ⟨false, 94376189743175823⟩), (⟨false, 1735713146655230⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S22G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5363889552683284⟩, ⟨false, 34165297818867432⟩), (⟨false, 5217527898866555⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S22G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2735366231964099⟩, ⟨false, 4585195693079915⟩), (⟨false, 2221527095800109⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138090705132226⟩, ⟨false, 75963714839055⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 365810798828502⟩, ⟨false, 237510462604650⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1588732162859513⟩, ⟨false, 1264921267793043⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3353863337252278⟩, ⟨false, 2990345919356538⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4369622221634298⟩, ⟨false, 4176902001483381⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2730706771328821⟩, ⟨false, 2705277085197250⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c
      ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S22G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S22G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨247516610929, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨100, 103⟩ ⟨1, 1⟩ ownCap1011B0S22G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1623313272783454⟩, ⟨false, 94376189743175823⟩), (⟨false, 1735713146655230⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5363889552683284⟩, ⟨false, 34165297818867432⟩), (⟨false, 5217527898866555⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2735366231964099⟩, ⟨false, 4585195693079915⟩), (⟨false, 2221527095800109⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138090705132226⟩, ⟨false, 75963714839055⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 365810798828502⟩, ⟨false, 237510462604650⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1588732162859513⟩, ⟨false, 1264921267793043⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3353863337252278⟩, ⟨false, 2990345919356538⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4369622221634298⟩, ⟨false, 4176902001483381⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2730706771328821⟩, ⟨false, 2705277085197250⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S22G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨247516610929, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328978043696006204⟩ ⟨100, 103⟩ ⟨1, 1⟩ ownCap1011B0S22G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S22G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S22G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S22G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S22G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 54575825151097879⟩, ⟨false, 54575825151097879⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S22G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S22G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S22G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ownCap1011B0S22G0B0.c ⟨⟨false, 2328978043696006204⟩, ⟨false, 2328978043696006204⟩⟩ ⟨⟨false, 1287442738733653018⟩, ⟨false, 1287442738733653018⟩⟩ ⟨⟨false, 2583454883113574⟩, ⟨false, 2583454883113574⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S22G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S22G0B0_fin

private theorem ownCap1011B0S22G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨1647, 1600⟩ ⟨103, 100⟩ ⟨23, 10⟩ ⟨247516610929, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2328978043696006204⟩ ownCap1011B0S22G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S22G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S22G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S22G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip22_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip22 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip22_head ownCap1011B0Strip22_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S22G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S22G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip23_dbase :
    computeStripDBaseHi ownCap1011B0Strip23.rhoLo ownCap1011B0Strip23.rhoHi ownCap1011B0Strip23.R
      ownCap1011B0Strip23.bRhoHiHi ownCap1011B0Strip23.bRhoLoHi ownCap1011B0Strip23.sRhoLo = some ⟨false, 2329461647155357333⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip23_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip23 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S23G0_head :
    checkSupportHGroupHeader ⟨1649, 1600⟩ ownCap1011B0S23G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S23G0B0_bds :
    computeSubcellBounds ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ⟨989860902853, 1000000000000⟩ ⟨false, 2329461647155357333⟩
      ⟨1600, 1649⟩ ⟨1, 1⟩ ownCap1011B0S23G0B0 =
      some (⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩, ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩, ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩, ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S23G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1637831047763257⟩, ⟨false, 94376189743175823⟩), (⟨false, 1751252739568484⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S23G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5397359210433908⟩, ⟨false, 34165297818867432⟩), (⟨false, 5250290241016262⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S23G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2747916222695576⟩, ⟨false, 4585195693079915⟩), (⟨false, 2231760547661962⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138483483895788⟩, ⟨false, 76192895663959⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 369718694920121⟩, ⟨false, 240128532692958⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1596793295433162⟩, ⟨false, 1271943747265270⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3364943300309556⟩, ⟨false, 3001176366944461⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4378192633650129⟩, ⟨false, 4185887741734572⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2732966461304600⟩, ⟨false, 2707734098143846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c
      ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S23G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S23G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ⟨989860902853, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨1600, 1649⟩ ⟨1, 1⟩ ownCap1011B0S23G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1637831047763257⟩, ⟨false, 94376189743175823⟩), (⟨false, 1751252739568484⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5397359210433908⟩, ⟨false, 34165297818867432⟩), (⟨false, 5250290241016262⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2747916222695576⟩, ⟨false, 4585195693079915⟩), (⟨false, 2231760547661962⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138483483895788⟩, ⟨false, 76192895663959⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 369718694920121⟩, ⟨false, 240128532692958⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1596793295433162⟩, ⟨false, 1271943747265270⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3364943300309556⟩, ⟨false, 3001176366944461⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4378192633650129⟩, ⟨false, 4185887741734572⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2732966461304600⟩, ⟨false, 2707734098143846⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S23G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ⟨989860902853, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2329461647155357333⟩ ⟨1600, 1649⟩ ⟨1, 1⟩ ownCap1011B0S23G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S23G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S23G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S23G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S23G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 55146164977763392⟩, ⟨false, 55146164977763392⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S23G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S23G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S23G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ownCap1011B0S23G0B0.c ⟨⟨false, 2329461647155357333⟩, ⟨false, 2329461647155357333⟩⟩ ⟨⟨false, 1290245264444628142⟩, ⟨false, 1290245264444628142⟩⟩ ⟨⟨false, 2637733357911240⟩, ⟨false, 2637733357911240⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S23G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S23G0B0_fin

private theorem ownCap1011B0S23G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨103, 100⟩ ⟨1649, 1600⟩ ⟨23, 10⟩ ⟨989860902853, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2329461647155357333⟩ ownCap1011B0S23G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S23G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S23G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S23G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip23_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip23 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip23_head ownCap1011B0Strip23_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S23G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S23G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip24_dbase :
    computeStripDBaseHi ownCap1011B0Strip24.rhoLo ownCap1011B0Strip24.rhoHi ownCap1011B0Strip24.R
      ownCap1011B0Strip24.bRhoHiHi ownCap1011B0Strip24.bRhoLoHi ownCap1011B0Strip24.sRhoLo = some ⟨false, 2329945316648287639⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip24_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip24 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S24G0_head :
    checkSupportHGroupHeader ⟨33, 32⟩ ownCap1011B0S24G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S24G0B0_bds :
    computeSubcellBounds ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ⟨197931083853, 200000000000⟩ ⟨false, 2329945316648287639⟩
      ⟨32, 33⟩ ⟨1, 1⟩ ownCap1011B0S24G0B0 =
      some (⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩, ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩, ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩, ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S24G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1652225636641771⟩, ⟨false, 94376189743175823⟩), (⟨false, 1766660338223306⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S24G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5430565751197546⟩, ⟨false, 34165297818867432⟩), (⟨false, 5282800141364196⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S24G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2760418221687786⟩, ⟨false, 4585195693079915⟩), (⟨false, 2241954381123743⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138877480088754⟩, ⟨false, 76422806658642⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 373689279752378⟩, ⟨false, 242788842902221⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1604880785281333⟩, ⟨false, 1278992586557220⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3376038290366188⟩, ⟨false, 3012024972475318⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4386757679896065⟩, ⟨false, 4194869570543289⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2735216056642640⟩, ⟨false, 2710180335828294⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c
      ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S24G0B0.highPanels =
      [some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S24G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ⟨197931083853, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨32, 33⟩ ⟨1, 1⟩ ownCap1011B0S24G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1652225636641771⟩, ⟨false, 94376189743175823⟩), (⟨false, 1766660338223306⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5430565751197546⟩, ⟨false, 34165297818867432⟩), (⟨false, 5282800141364196⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2760418221687786⟩, ⟨false, 4585195693079915⟩), (⟨false, 2241954381123743⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42471, 81920⟩, [⟨false, 138877480088754⟩, ⟨false, 76422806658642⟩]⟩,
      some ⟨⟨42471, 81920⟩, ⟨24385, 32768⟩, [⟨false, 373689279752378⟩, ⟨false, 242788842902221⟩]⟩,
      some ⟨⟨24385, 32768⟩, ⟨66331, 81920⟩, [⟨false, 1604880785281333⟩, ⟨false, 1278992586557220⟩]⟩,
      some ⟨⟨66331, 81920⟩, ⟨71103, 81920⟩, [⟨false, 3376038290366188⟩, ⟨false, 3012024972475318⟩]⟩,
      some ⟨⟨71103, 81920⟩, ⟨15175, 16384⟩, [⟨false, 4386757679896065⟩, ⟨false, 4194869570543289⟩]⟩,
      some ⟨⟨15175, 16384⟩, ⟨80647, 81920⟩, [⟨false, 2735216056642640⟩, ⟨false, 2710180335828294⟩]⟩,
      some ⟨⟨80647, 81920⟩, ⟨1023, 1024⟩, [⟨false, 138662288436154⟩, ⟨false, 138662288436154⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S24G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ⟨197931083853, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2329945316648287639⟩ ⟨32, 33⟩ ⟨1, 1⟩ ownCap1011B0S24G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S24G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S24G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S24G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S24G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 55710859561917245⟩, ⟨false, 55710859561917245⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S24G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S24G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S24G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ownCap1011B0S24G0B0.c ⟨⟨false, 2329945316648287639⟩, ⟨false, 2329945316648287639⟩⟩ ⟨⟨false, 1293047790155603266⟩, ⟨false, 1293047790155603266⟩⟩ ⟨⟨false, 2692030516150400⟩, ⟨false, 2692030516150400⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S24G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S24G0B0_fin

private theorem ownCap1011B0S24G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨1649, 1600⟩ ⟨33, 32⟩ ⟨23, 10⟩ ⟨197931083853, 200000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2329945316648287639⟩ ownCap1011B0S24G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S24G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S24G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S24G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip24_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip24 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip24_head ownCap1011B0Strip24_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S24G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S24G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip25_dbase :
    computeStripDBaseHi ownCap1011B0Strip25.rhoLo ownCap1011B0Strip25.rhoHi ownCap1011B0Strip25.R
      ownCap1011B0Strip25.bRhoHiHi ownCap1011B0Strip25.bRhoLoHi ownCap1011B0Strip25.sRhoLo = some ⟨false, 2330912853683004312⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip25_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip25 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S25G0_head :
    checkSupportHGroupHeader ⟨413, 400⟩ ownCap1011B0S25G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S25G0B0_bds :
    computeSubcellBounds ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623869, 1000000000000⟩ ⟨false, 2330912853683004312⟩
      ⟨400, 413⟩ ⟨1, 1⟩ ownCap1011B0S25G0B0 =
      some (⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩, ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩, ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩, ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S25G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1680797027867735⟩, ⟨false, 94376189743175823⟩), (⟨false, 1797240687104461⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S25G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5497584519228179⟩, ⟨false, 34165297818867432⟩), (⟨false, 5348387459737267⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S25G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2785280905686692⟩, ⟨false, 4585195693079915⟩), (⟨false, 2262225396890103⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 139668031750286⟩, ⟨false, 76884582196338⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 306665183906926⟩, ⟨false, 194758094795918⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1548789810257956⟩, ⟨false, 1222446714576274⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3283219282981931⟩, ⟨false, 2914900325964303⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4408792684329604⟩, ⟨false, 4203661519660729⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2924623562971067⟩, ⟨false, 2894600404440280⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c
      ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S25G0B0.highPanels =
      [some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211361580232811⟩, ⟨false, 211343509092935⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S25G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623869, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨400, 413⟩ ⟨1, 1⟩ ownCap1011B0S25G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1680797027867735⟩, ⟨false, 94376189743175823⟩), (⟨false, 1797240687104461⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5497584519228179⟩, ⟨false, 34165297818867432⟩), (⟨false, 5348387459737267⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2785280905686692⟩, ⟨false, 4585195693079915⟩), (⟨false, 2262225396890103⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 139668031750286⟩, ⟨false, 76884582196338⟩]⟩,
      some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 306665183906926⟩, ⟨false, 194758094795918⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1548789810257956⟩, ⟨false, 1222446714576274⟩]⟩,
      some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3283219282981931⟩, ⟨false, 2914900325964303⟩]⟩,
      some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4408792684329604⟩, ⟨false, 4203661519660729⟩]⟩,
      some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2924623562971067⟩, ⟨false, 2894600404440280⟩]⟩,
      some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211361580232811⟩, ⟨false, 211343509092935⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S25G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623869, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2330912853683004312⟩ ⟨400, 413⟩ ⟨1, 1⟩ ownCap1011B0S25G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S25G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S25G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S25G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S25G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 56823984647451702⟩, ⟨false, 56823984647451702⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S25G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S25G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S25G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ownCap1011B0S25G0B0.c ⟨⟨false, 2330912853683004312⟩, ⟨false, 2330912853683004312⟩⟩ ⟨⟨false, 1298652841577553519⟩, ⟨false, 1298652841577553519⟩⟩ ⟨⟨false, 2800680894849752⟩, ⟨false, 2800680894849752⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S25G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S25G0B0_fin

private theorem ownCap1011B0S25G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨33, 32⟩ ⟨413, 400⟩ ⟨23, 10⟩ ⟨989244623869, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2330912853683004312⟩ ownCap1011B0S25G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S25G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S25G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S25G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip25_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip25 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip25_head ownCap1011B0Strip25_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S25G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S25G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip26_dbase :
    computeStripDBaseHi ownCap1011B0Strip26.rhoLo ownCap1011B0Strip26.rhoHi ownCap1011B0Strip26.R
      ownCap1011B0Strip26.bRhoHiHi ownCap1011B0Strip26.bRhoLoHi ownCap1011B0Strip26.sRhoLo = some ⟨false, 2331880654686016995⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip26_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip26 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S26G0_head :
    checkSupportHGroupHeader ⟨827, 800⟩ ownCap1011B0S26G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S26G0B0_bds :
    computeSubcellBounds ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ⟨988834057429, 1000000000000⟩ ⟨false, 2331880654686016995⟩
      ⟨800, 827⟩ ⟨1, 1⟩ ownCap1011B0S26G0B0 =
      some (⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩, ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩, ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩, ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S26G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1708771428137207⟩, ⟨false, 94376189743175823⟩), (⟨false, 1827182832192433⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S26G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5562622164948614⟩, ⟨false, 34165297818867432⟩), (⟨false, 5412057951560741⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S26G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2809925056706981⟩, ⟨false, 4585195693079915⟩), (⟨false, 2282314476954293⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 140491302800487⟩, ⟨false, 77358529712166⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 314052497288386⟩, ⟨false, 199595807480554⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1564922672645274⟩, ⟨false, 1236373310847974⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3305368185196711⟩, ⟨false, 2936461117927768⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4426583872325818⟩, ⟨false, 4222269066422800⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2929721098286470⟩, ⟨false, 2900137535222516⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c
      ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S26G0B0.highPanels =
      [some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211381874983020⟩, ⟨false, 211365828080446⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S26G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ⟨988834057429, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 827⟩ ⟨1, 1⟩ ownCap1011B0S26G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1708771428137207⟩, ⟨false, 94376189743175823⟩), (⟨false, 1827182832192433⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5562622164948614⟩, ⟨false, 34165297818867432⟩), (⟨false, 5412057951560741⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2809925056706981⟩, ⟨false, 4585195693079915⟩), (⟨false, 2282314476954293⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 140491302800487⟩, ⟨false, 77358529712166⟩]⟩,
      some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 314052497288386⟩, ⟨false, 199595807480554⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1564922672645274⟩, ⟨false, 1236373310847974⟩]⟩,
      some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3305368185196711⟩, ⟨false, 2936461117927768⟩]⟩,
      some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4426583872325818⟩, ⟨false, 4222269066422800⟩]⟩,
      some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2929721098286470⟩, ⟨false, 2900137535222516⟩]⟩,
      some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211381874983020⟩, ⟨false, 211365828080446⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S26G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ⟨988834057429, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2331880654686016995⟩ ⟨800, 827⟩ ⟨1, 1⟩ ownCap1011B0S26G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S26G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S26G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S26G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S26G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 57916463922242108⟩, ⟨false, 57916463922242108⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S26G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S26G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S26G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ownCap1011B0S26G0B0.c ⟨⟨false, 2331880654686016995⟩, ⟨false, 2331880654686016995⟩⟩ ⟨⟨false, 1304257892999503772⟩, ⟨false, 1304257892999503772⟩⟩ ⟨⟨false, 2909406043562535⟩, ⟨false, 2909406043562535⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S26G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S26G0B0_fin

private theorem ownCap1011B0S26G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨413, 400⟩ ⟨827, 800⟩ ⟨23, 10⟩ ⟨988834057429, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2331880654686016995⟩ ownCap1011B0S26G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S26G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S26G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S26G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip26_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip26 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip26_head ownCap1011B0Strip26_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S26G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S26G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip27_dbase :
    computeStripDBaseHi ownCap1011B0Strip27.rhoLo ownCap1011B0Strip27.rhoHi ownCap1011B0Strip27.R
      ownCap1011B0Strip27.bRhoHiHi ownCap1011B0Strip27.bRhoLoHi ownCap1011B0Strip27.sRhoLo = some ⟨false, 2332848719544339378⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip27_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip27 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S27G0_head :
    checkSupportHGroupHeader ⟨207, 200⟩ ownCap1011B0S27G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S27G0B0_bds :
    computeSubcellBounds ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ⟨988423719847, 1000000000000⟩ ⟨false, 2332848719544339378⟩
      ⟨200, 207⟩ ⟨1, 1⟩ ownCap1011B0S27G0B0 =
      some (⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩, ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩, ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩, ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S27G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1736312404984426⟩, ⟨false, 94376189743175823⟩), (⟨false, 1856660612181282⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S27G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5626947940368508⟩, ⟨false, 34165297818867432⟩), (⟨false, 5475027353770112⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S27G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2834257460997247⟩, ⟨false, 4585195693079915⟩), (⟨false, 2302141119659427⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 141293169640484⟩, ⟨false, 77826586378496⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 321711693063252⟩, ⟨false, 204616692488907⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1581165227965817⟩, ⟨false, 1250408351925829⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3327580623345886⟩, ⟨false, 2958097869441600⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4444356489489964⟩, ⟨false, 4240864473408230⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2934776103209731⟩, ⟨false, 2905629412104464⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c
      ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S27G0B0.highPanels =
      [some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211400956222348⟩, ⟨false, 211386813087313⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S27G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ⟨988423719847, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨200, 207⟩ ⟨1, 1⟩ ownCap1011B0S27G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1736312404984426⟩, ⟨false, 94376189743175823⟩), (⟨false, 1856660612181282⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5626947940368508⟩, ⟨false, 34165297818867432⟩), (⟨false, 5475027353770112⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2834257460997247⟩, ⟨false, 4585195693079915⟩), (⟨false, 2302141119659427⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 141293169640484⟩, ⟨false, 77826586378496⟩]⟩,
      some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 321711693063252⟩, ⟨false, 204616692488907⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1581165227965817⟩, ⟨false, 1250408351925829⟩]⟩,
      some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3327580623345886⟩, ⟨false, 2958097869441600⟩]⟩,
      some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4444356489489964⟩, ⟨false, 4240864473408230⟩]⟩,
      some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2934776103209731⟩, ⟨false, 2905629412104464⟩]⟩,
      some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211400956222348⟩, ⟨false, 211386813087313⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S27G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ⟨988423719847, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2332848719544339378⟩ ⟨200, 207⟩ ⟨1, 1⟩ ownCap1011B0S27G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S27G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S27G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S27G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S27G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 58989444710332462⟩, ⟨false, 58989444710332462⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S27G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S27G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S27G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ownCap1011B0S27G0B0.c ⟨⟨false, 2332848719544339378⟩, ⟨false, 2332848719544339378⟩⟩ ⟨⟨false, 1309862944421454024⟩, ⟨false, 1309862944421454024⟩⟩ ⟨⟨false, 3018205986555856⟩, ⟨false, 3018205986555856⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S27G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S27G0B0_fin

private theorem ownCap1011B0S27G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨827, 800⟩ ⟨207, 200⟩ ⟨23, 10⟩ ⟨988423719847, 1000000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2332848719544339378⟩ ownCap1011B0S27G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S27G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S27G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S27G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip27_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip27 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip27_head ownCap1011B0Strip27_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S27G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S27G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip28_dbase :
    computeStripDBaseHi ownCap1011B0Strip28.rhoLo ownCap1011B0Strip28.rhoHi ownCap1011B0Strip28.R
      ownCap1011B0Strip28.bRhoHiHi ownCap1011B0Strip28.bRhoLoHi ownCap1011B0Strip28.sRhoLo = some ⟨false, 2333817048146138076⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip28_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip28 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S28G0_head :
    checkSupportHGroupHeader ⟨829, 800⟩ ownCap1011B0S28G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S28G0B0_bds :
    computeSubcellBounds ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨494006805513, 500000000000⟩ ⟨false, 2333817048146138076⟩
      ⟨800, 829⟩ ⟨1, 1⟩ ownCap1011B0S28G0B0 =
      some (⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩, ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩, ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩, ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S28G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1763440450673765⟩, ⟨false, 94376189743175823⟩), (⟨false, 1885696003209920⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S28G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5690586907744025⟩, ⟨false, 34165297818867432⟩), (⟨false, 5537320495402111⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S28G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2858345224923516⟩, ⟨false, 4585195693079915⟩), (⟨false, 2321764191918642⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 142065862343739⟩, ⟨false, 78286216726299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 329655911689264⟩, ⟨false, 209830630174549⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1597517672274707⟩, ⟨false, 1264552159240445⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3349856164230464⟩, ⟨false, 2979810283285444⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4462109968683653⟩, ⟨false, 4259447097985957⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2939788429360823⟩, ⟨false, 2911075848984200⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c
      ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S28G0B0.highPanels =
      [some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211418825080442⟩, ⟨false, 211406465250765⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S28G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨494006805513, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨800, 829⟩ ⟨1, 1⟩ ownCap1011B0S28G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1763440450673765⟩, ⟨false, 94376189743175823⟩), (⟨false, 1885696003209920⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5690586907744025⟩, ⟨false, 34165297818867432⟩), (⟨false, 5537320495402111⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2858345224923516⟩, ⟨false, 4585195693079915⟩), (⟨false, 2321764191918642⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 142065862343739⟩, ⟨false, 78286216726299⟩]⟩,
      some ⟨⟨83749, 163840⟩, ⟨30183, 40960⟩, [⟨false, 329655911689264⟩, ⟨false, 209830630174549⟩]⟩,
      some ⟨⟨30183, 40960⟩, ⟨264131, 327680⟩, [⟨false, 1597517672274707⟩, ⟨false, 1264552159240445⟩]⟩,
      some ⟨⟨264131, 327680⟩, ⟨283219, 327680⟩, [⟨false, 3349856164230464⟩, ⟨false, 2979810283285444⟩]⟩,
      some ⟨⟨283219, 327680⟩, ⟨302307, 327680⟩, [⟨false, 4462109968683653⟩, ⟨false, 4259447097985957⟩]⟩,
      some ⟨⟨302307, 327680⟩, ⟨64279, 65536⟩, [⟨false, 2939788429360823⟩, ⟨false, 2911075848984200⟩]⟩,
      some ⟨⟨64279, 65536⟩, ⟨1023, 1024⟩, [⟨false, 211418825080442⟩, ⟨false, 211406465250765⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S28G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨494006805513, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2333817048146138076⟩ ⟨800, 829⟩ ⟨1, 1⟩ ownCap1011B0S28G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S28G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S28G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S28G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S28G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 60043972562001967⟩, ⟨false, 60043972562001967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S28G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S28G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S28G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ownCap1011B0S28G0B0.c ⟨⟨false, 2333817048146138076⟩, ⟨false, 2333817048146138076⟩⟩ ⟨⟨false, 1315467995843404273⟩, ⟨false, 1315467995843404273⟩⟩ ⟨⟨false, 3127080748013167⟩, ⟨false, 3127080748013167⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S28G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S28G0B0_fin

private theorem ownCap1011B0S28G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨207, 200⟩ ⟨829, 800⟩ ⟨23, 10⟩ ⟨494006805513, 500000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2333817048146138076⟩ ownCap1011B0S28G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S28G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S28G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S28G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip28_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip28 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip28_head ownCap1011B0Strip28_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S28G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S28G0_ok
  | tail _ hgrp => nomatch hgrp

private theorem ownCap1011B0Strip29_dbase :
    computeStripDBaseHi ownCap1011B0Strip29.rhoLo ownCap1011B0Strip29.rhoHi ownCap1011B0Strip29.R
      ownCap1011B0Strip29.bRhoHiHi ownCap1011B0Strip29.bRhoLoHi ownCap1011B0Strip29.sRhoLo = some ⟨false, 2334785640378426783⟩ := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0Strip29_head :
    checkSupportStripHeader [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip29 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S29G0_head :
    checkSupportHGroupHeader ⟨83, 80⟩ ownCap1011B0S29G0 = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S29G0B0_bds :
    computeSubcellBounds ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ⟨246900932717, 250000000000⟩ ⟨false, 2334785640378426783⟩
      ⟨80, 83⟩ ⟨1, 1⟩ ownCap1011B0S29G0B0 =
      some (⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩, ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩, ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩, ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_low0 :
    evalSupportLowChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S29G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1790174499214998⟩, ⟨false, 94376189743175823⟩), (⟨false, 1914309308778218⟩, ⟨false, 93023026105055903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_low1 :
    evalSupportLowChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S29G0B0.lowPanels =
      [some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5753562703211457⟩, ⟨false, 34165297818867432⟩), (⟨false, 5598960775615806⟩, ⟨false, 30937424722271851⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_low2 :
    evalSupportLowChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S29G0B0.lowPanels =
      [some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2882186913944400⟩, ⟨false, 4585195693079915⟩), (⟨false, 2341182637185249⟩, ⟨false, 3493336148239648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high0 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 142877001571272⟩, ⟨false, 78760047873019⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high1 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨83749, 163840⟩, ⟨119539, 163840⟩, [⟨false, 272308828507569⟩, ⟨false, 169298528836545⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high2 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨119539, 163840⟩, ⟨131469, 163840⟩, [⟨false, 1534603401094356⟩, ⟨false, 1203146779118592⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high3 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3253779034505261⟩, ⟨false, 2879996642627529⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high4 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4476288266995635⟩, ⟨false, 4260254543994000⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high5 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3123522723985816⟩, ⟨false, 3089348223248740⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_high6 :
    evalSupportHighChunk16 [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c
      ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 ownCap1011B0S29G0B0.highPanels =
      [some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299247883899360⟩, ⟨false, 299201352419355⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem ownCap1011B0S29G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ⟨246900932717, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨80, 83⟩ ⟨1, 1⟩ ownCap1011B0S29G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨683, 6720⟩, [(⟨false, 1790174499214998⟩, ⟨false, 94376189743175823⟩), (⟨false, 1914309308778218⟩, ⟨false, 93023026105055903⟩)]⟩,
      some ⟨⟨683, 6720⟩, ⟨457, 2240⟩, [(⟨false, 5753562703211457⟩, ⟨false, 34165297818867432⟩), (⟨false, 5598960775615806⟩, ⟨false, 30937424722271851⟩)]⟩,
      some ⟨⟨457, 2240⟩, ⟨3, 10⟩, [(⟨false, 2882186913944400⟩, ⟨false, 4585195693079915⟩), (⟨false, 2341182637185249⟩, ⟨false, 3493336148239648⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨83749, 163840⟩, [⟨false, 142877001571272⟩, ⟨false, 78760047873019⟩]⟩,
      some ⟨⟨83749, 163840⟩, ⟨119539, 163840⟩, [⟨false, 272308828507569⟩, ⟨false, 169298528836545⟩]⟩,
      some ⟨⟨119539, 163840⟩, ⟨131469, 163840⟩, [⟨false, 1534603401094356⟩, ⟨false, 1203146779118592⟩]⟩,
      some ⟨⟨131469, 163840⟩, ⟨141013, 163840⟩, [⟨false, 3253779034505261⟩, ⟨false, 2879996642627529⟩]⟩,
      some ⟨⟨141013, 163840⟩, ⟨150557, 163840⟩, [⟨false, 4476288266995635⟩, ⟨false, 4260254543994000⟩]⟩,
      some ⟨⟨150557, 163840⟩, ⟨160101, 163840⟩, [⟨false, 3123522723985816⟩, ⟨false, 3089348223248740⟩]⟩,
      some ⟨⟨160101, 163840⟩, ⟨1023, 1024⟩, [⟨false, 299247883899360⟩, ⟨false, 299201352419355⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem ownCap1011B0S29G0B0_ok :
    checkSupportSubcellSpec [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ⟨246900932717, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2334785640378426783⟩ ⟨80, 83⟩ ⟨1, 1⟩ ownCap1011B0S29G0B0 = true :=
  checkSupportSubcellSpec_of_chunks ownCap1011B0S29G0B0_bds ownCap1011B0Sl01_a0_eq ownCap1011B0Sl01_endN_eq ownCap1011B0Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S29G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S29G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_low1 (Eq.trans (evalSupportLowChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S29G0B0.lowPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_low2 (rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 61081003450883182⟩, ⟨false, 61081003450883182⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (ownCap1011B0S29G0B0.lowPanels))) = [])))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high1 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high2 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 3 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high3 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 4 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high4 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 5 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high5 (Eq.trans (evalSupportHighChunks_step [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 6 (ownCap1011B0S29G0B0.highPanels)) (congrArg₂ List.append ownCap1011B0S29G0B0_high6 (rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ownCap1011B0S29G0B0.c ⟨⟨false, 2334785640378426783⟩, ⟨false, 2334785640378426783⟩⟩ ⟨⟨false, 1321073047265354526⟩, ⟨false, 1321073047265354526⟩⟩ ⟨⟨false, 3236030352160929⟩, ⟨false, 3236030352160929⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 7 (ownCap1011B0S29G0B0.highPanels))) = [])))))))))))))))
    ownCap1011B0S29G0B0_fin

private theorem ownCap1011B0S29G0_ok :
    checkSupportHGroupSpec [10, 11] ⟨829, 800⟩ ⟨83, 80⟩ ⟨23, 10⟩ ⟨246900932717, 250000000000⟩
      ⟨1, 1024⟩ ⟨1047, 2500⟩ ⟨false, 2334785640378426783⟩ ownCap1011B0S29G0 = true := by
  refine checkSupportHGroupSpec_of_subcells ownCap1011B0S29G0_head ?_
  intro sc hsc
  change sc ∈ [ownCap1011B0S29G0B0] at hsc
  cases hsc with
  | head => exact ownCap1011B0S29G0B0_ok
  | tail _ hsc => nomatch hsc

theorem ownCap1011B0Strip29_ok :
    checkSupportStripSpec [10, 11] ⟨1, 1024⟩ ⟨1047, 2500⟩ ownCap1011B0Strip29 = true := by
  refine checkSupportStripSpec_of_hGroups ownCap1011B0Strip29_head ownCap1011B0Strip29_dbase ?_
  intro grp hgrp
  change grp ∈ [ownCap1011B0S29G0] at hgrp
  cases hgrp with
  | head => exact ownCap1011B0S29G0_ok
  | tail _ hgrp => nomatch hgrp

end BerryEsseen
