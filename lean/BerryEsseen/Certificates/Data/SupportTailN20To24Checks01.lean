module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN20To24Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `20 ≤ n ≤ 24` on `[19/10, 13/2]` (`R = 2r + 5/2`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN20To24Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip05_dbase :
    computeStripDBaseHi supTailN20To24Strip05.rhoLo supTailN20To24Strip05.rhoHi supTailN20To24Strip05.R
      supTailN20To24Strip05.bRhoHiHi supTailN20To24Strip05.bRhoLoHi supTailN20To24Strip05.sRhoLo = some ⟨false, 4926608179066288209⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip05_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G0_head :
    checkSupportHGroupHeader ⟨61, 20⟩ supTailN20To24S05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G0B0_bds :
    computeSubcellBounds ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩ ⟨false, 4926608179066288209⟩
      ⟨16393, 50000⟩ ⟨66393, 100000⟩ supTailN20To24S05G0B0 =
      some (⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩, ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩, ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩, ⟨⟨false, 576290407516101231⟩, ⟨false, 576290407516101231⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c
      ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 576290407516101231⟩, ⟨false, 576290407516101231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 65873856613848891⟩, ⟨false, 169805350338453171⟩), (⟨false, 66087170496985640⟩, ⟨false, 166565685948844754⟩), (⟨false, 66215214641221823⟩, ⟨false, 163485053356958219⟩), (⟨false, 66271014560524563⟩, ⟨false, 160552543782383711⟩), (⟨false, 66280030777152029⟩, ⟨false, 157758199772984755⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c
      ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G0B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1683, 2048⟩, [⟨false, 31908772410927086⟩, ⟨false, 28766093612869516⟩, ⟨false, 25967239468448134⟩, ⟨false, 23472108431162904⟩, ⟨false, 21245476756443480⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c
      ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S05G0B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11805426470250118⟩, ⟨false, 11565952196722762⟩, ⟨false, 11333328442479169⟩, ⟨false, 11107327710445219⟩, ⟨false, 10889576901716696⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨16393, 50000⟩ ⟨66393, 100000⟩ supTailN20To24S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 65873856613848891⟩, ⟨false, 169805350338453171⟩), (⟨false, 66087170496985640⟩, ⟨false, 166565685948844754⟩), (⟨false, 66215214641221823⟩, ⟨false, 163485053356958219⟩), (⟨false, 66271014560524563⟩, ⟨false, 160552543782383711⟩), (⟨false, 66280030777152029⟩, ⟨false, 157758199772984755⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1683, 2048⟩, [⟨false, 31908772410927086⟩, ⟨false, 28766093612869516⟩, ⟨false, 25967239468448134⟩, ⟨false, 23472108431162904⟩, ⟨false, 21245476756443480⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11805426470250118⟩, ⟨false, 11565952196722762⟩, ⟨false, 11333328442479169⟩, ⟨false, 11107327710445219⟩, ⟨false, 10889576901716696⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ ⟨16393, 50000⟩ ⟨66393, 100000⟩ supTailN20To24S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S05G0B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 576290407516101231⟩, ⟨false, 576290407516101231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 576290407516101231⟩, ⟨false, 576290407516101231⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S05G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G0B0.c ⟨⟨false, 4281869763604507190⟩, ⟨false, 4281869763604507190⟩⟩ ⟨⟨false, 23388227242685012816⟩, ⟨false, 23388227242685012816⟩⟩ ⟨⟨false, 288060056532925637⟩, ⟨false, 288060056532925637⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S05G0B0.highPanels))) = []))))))
    supTailN20To24S05G0B0_fin

private theorem supTailN20To24S05G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ supTailN20To24S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S05G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S05G1_head :
    checkSupportHGroupHeader ⟨61, 20⟩ supTailN20To24S05G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G1B0_bds :
    computeSubcellBounds ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩ ⟨false, 4926608179066288209⟩
      ⟨66393, 100000⟩ ⟨166393, 200000⟩ supTailN20To24S05G1B0 =
      some (⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩, ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩, ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩, ⟨⟨false, 572014366633898081⟩, ⟨false, 572014366633898081⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G1B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c
      ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 572014366633898081⟩, ⟨false, 572014366633898081⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 64036815484554953⟩, ⟨false, 177339027900624275⟩), (⟨false, 64004109905956243⟩, ⟨false, 173928476913063986⟩), (⟨false, 63885697964638673⟩, ⟨false, 170688107903198448⟩), (⟨false, 63707566766850944⟩, ⟨false, 167606044691942889⟩), (⟨false, 63473636446943235⟩, ⟨false, 164671397995096791⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G1B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c
      ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G1B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨1691, 2048⟩, [⟨false, 32592482442220012⟩, ⟨false, 29434393212512064⟩, ⟨false, 26608834369713537⟩, ⟨false, 24078877311699208⟩, ⟨false, 21811843310733234⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G1B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c
      ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S05G1B0.highPanels =
      [some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11231967953541204⟩, ⟨false, 10998971040671750⟩, ⟨false, 10772498650612524⟩, ⟨false, 10552340619486353⟩, ⟨false, 10338294041223505⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨66393, 100000⟩ ⟨166393, 200000⟩ supTailN20To24S05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 64036815484554953⟩, ⟨false, 177339027900624275⟩), (⟨false, 64004109905956243⟩, ⟨false, 173928476913063986⟩), (⟨false, 63885697964638673⟩, ⟨false, 170688107903198448⟩), (⟨false, 63707566766850944⟩, ⟨false, 167606044691942889⟩), (⟨false, 63473636446943235⟩, ⟨false, 164671397995096791⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨1691, 2048⟩, [⟨false, 32592482442220012⟩, ⟨false, 29434393212512064⟩, ⟨false, 26608834369713537⟩, ⟨false, 24078877311699208⟩, ⟨false, 21811843310733234⟩]⟩,
      some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11231967953541204⟩, ⟨false, 10998971040671750⟩, ⟨false, 10772498650612524⟩, ⟨false, 10552340619486353⟩, ⟨false, 10338294041223505⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G1B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ ⟨66393, 100000⟩ ⟨166393, 200000⟩ supTailN20To24S05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S05G1B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 572014366633898081⟩, ⟨false, 572014366633898081⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S05G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 572014366633898081⟩, ⟨false, 572014366633898081⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S05G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S05G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G1B0.c ⟨⟨false, 4438746362322737371⟩, ⟨false, 4438746362322737371⟩⟩ ⟨⟨false, 24801713398736066827⟩, ⟨false, 24801713398736066827⟩⟩ ⟨⟨false, 283801138523439069⟩, ⟨false, 283801138523439069⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S05G1B0.highPanels))) = []))))))
    supTailN20To24S05G1B0_fin

private theorem supTailN20To24S05G1_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ supTailN20To24S05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S05G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S05G1B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S05G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S05G2_head :
    checkSupportHGroupHeader ⟨61, 20⟩ supTailN20To24S05G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G2B0_bds :
    computeSubcellBounds ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩ ⟨false, 4926608179066288209⟩
      ⟨166393, 200000⟩ ⟨1, 1⟩ supTailN20To24S05G2B0 =
      some (⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩, ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩, ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩, ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G2B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c
      ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 33880273886094390⟩, ⟨false, 167009409273373677⟩), (⟨false, 34448680476100934⟩, ⟨false, 164621937790420741⟩), (⟨false, 34956878600299381⟩, ⟨false, 162311121738895953⟩), (⟨false, 35409087160287662⟩, ⟨false, 160073452468261582⟩), (⟨false, 35809303965264642⟩, ⟨false, 157905919678040744⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G2B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c
      ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S05G2B0.lowPanels =
      [some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 27125837170725291⟩, ⟨false, 12923620464888297⟩), (⟨false, 26285154004047777⟩, ⟨false, 11806243312762157⟩), (⟨false, 25422956947879651⟩, ⟨false, 10789256002915484⟩), (⟨false, 24548671109905288⟩, ⟨false, 9863288055036776⟩), (⟨false, 23670172111830333⟩, ⟨false, 9019875783780113⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G2B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c
      ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S05G2B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1687, 2048⟩, [⟨false, 33779023022608924⟩, ⟨false, 30597543047820564⟩, ⟨false, 27741178317622995⟩, ⟨false, 25174961357060515⟩, ⟨false, 22867813434336264⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G2B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c
      ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S05G2B0.highPanels =
      [some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11965166167741987⟩, ⟨false, 11738744701147877⟩, ⟨false, 11518221162841979⟩, ⟨false, 11303418521862596⟩, ⟨false, 11094165434085863⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S05G2B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨166393, 200000⟩ ⟨1, 1⟩ supTailN20To24S05G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 33880273886094390⟩, ⟨false, 167009409273373677⟩), (⟨false, 34448680476100934⟩, ⟨false, 164621937790420741⟩), (⟨false, 34956878600299381⟩, ⟨false, 162311121738895953⟩), (⟨false, 35409087160287662⟩, ⟨false, 160073452468261582⟩), (⟨false, 35809303965264642⟩, ⟨false, 157905919678040744⟩)]⟩,
      some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 27125837170725291⟩, ⟨false, 12923620464888297⟩), (⟨false, 26285154004047777⟩, ⟨false, 11806243312762157⟩), (⟨false, 25422956947879651⟩, ⟨false, 10789256002915484⟩), (⟨false, 24548671109905288⟩, ⟨false, 9863288055036776⟩), (⟨false, 23670172111830333⟩, ⟨false, 9019875783780113⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1687, 2048⟩, [⟨false, 33779023022608924⟩, ⟨false, 30597543047820564⟩, ⟨false, 27741178317622995⟩, ⟨false, 25174961357060515⟩, ⟨false, 22867813434336264⟩]⟩,
      some ⟨⟨1687, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11965166167741987⟩, ⟨false, 11738744701147877⟩, ⟨false, 11518221162841979⟩, ⟨false, 11303418521862596⟩, ⟨false, 11094165434085863⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S05G2B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ ⟨166393, 200000⟩ ⟨1, 1⟩ supTailN20To24S05G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S05G2B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G2B0.lowPanels)) (congrArg₂ List.append supTailN20To24S05G2B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S05G2B0.lowPanels)) (congrArg₂ List.append supTailN20To24S05G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 563843391457364313⟩, ⟨false, 563843391457364313⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S05G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S05G2B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G2B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S05G2B0.highPanels)) (congrArg₂ List.append supTailN20To24S05G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ supTailN20To24S05G2B0.c ⟨⟨false, 4536549175664058505⟩, ⟨false, 4536549175664058505⟩⟩ ⟨⟨false, 25089092276295021379⟩, ⟨false, 25089092276295021379⟩⟩ ⟨⟨false, 275751097381564540⟩, ⟨false, 275751097381564540⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S05G2B0.highPanels))) = []))))))
    supTailN20To24S05G2B0_fin

private theorem supTailN20To24S05G2_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨221, 80⟩ ⟨61, 20⟩ ⟨43, 5⟩ ⟨554813693, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4926608179066288209⟩ supTailN20To24S05G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S05G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S05G2B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S05G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip05_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip05_head supTailN20To24Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S05G0, supTailN20To24S05G1, supTailN20To24S05G2] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN20To24S05G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN20To24S05G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN20To24Strip06_dbase :
    computeStripDBaseHi supTailN20To24Strip06.rhoLo supTailN20To24Strip06.rhoHi supTailN20To24Strip06.R
      supTailN20To24Strip06.bRhoHiHi supTailN20To24Strip06.bRhoLoHi supTailN20To24Strip06.sRhoLo = some ⟨false, 5277737847327807077⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip06_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S06G0_head :
    checkSupportHGroupHeader ⟨267, 80⟩ supTailN20To24S06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S06G0B0_bds :
    computeSubcellBounds ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩ ⟨false, 5277737847327807077⟩
      ⟨14981, 50000⟩ ⟨64981, 100000⟩ supTailN20To24S06G0B0 =
      some (⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩, ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩, ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩, ⟨⟨false, 633521553939918036⟩, ⟨false, 633521553939918036⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c
      ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 633521553939918036⟩, ⟨false, 633521553939918036⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 73615323806480526⟩, ⟨false, 181866877284830134⟩), (⟨false, 73949368892361333⟩, ⟨false, 178450657776099573⟩), (⟨false, 74183019728080752⟩, ⟨false, 175199268443532336⟩), (⟨false, 74329973418548674⟩, ⟨false, 172101689578588084⟩), (⟨false, 74409355275837553⟩, ⟨false, 169147723990972567⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c
      ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S06G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨7113, 8192⟩, [⟨false, 43542030791984190⟩, ⟨false, 39981343533463384⟩, ⟨false, 36765569382716070⟩, ⟨false, 33858929051369351⟩, ⟨false, 31229484246542936⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c
      ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S06G0B0.highPanels =
      [some ⟨⟨7113, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7774626529611722⟩, ⟨false, 7678922290813497⟩, ⟨false, 7584709933182152⟩, ⟨false, 7491963959950130⟩, ⟨false, 7400659328355203⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨14981, 50000⟩ ⟨64981, 100000⟩ supTailN20To24S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨8, 25⟩, [(⟨false, 73615323806480526⟩, ⟨false, 181866877284830134⟩), (⟨false, 73949368892361333⟩, ⟨false, 178450657776099573⟩), (⟨false, 74183019728080752⟩, ⟨false, 175199268443532336⟩), (⟨false, 74329973418548674⟩, ⟨false, 172101689578588084⟩), (⟨false, 74409355275837553⟩, ⟨false, 169147723990972567⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨7113, 8192⟩, [⟨false, 43542030791984190⟩, ⟨false, 39981343533463384⟩, ⟨false, 36765569382716070⟩, ⟨false, 33858929051369351⟩, ⟨false, 31229484246542936⟩]⟩,
      some ⟨⟨7113, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7774626529611722⟩, ⟨false, 7678922290813497⟩, ⟨false, 7584709933182152⟩, ⟨false, 7491963959950130⟩, ⟨false, 7400659328355203⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S06G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5277737847327807077⟩ ⟨14981, 50000⟩ ⟨64981, 100000⟩ supTailN20To24S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S06G0B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 633521553939918036⟩, ⟨false, 633521553939918036⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S06G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S06G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 633521553939918036⟩, ⟨false, 633521553939918036⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S06G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S06G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S06G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G0B0.c ⟨⟨false, 4597055444533927017⟩, ⟨false, 4597055444533927017⟩⟩ ⟨⟨false, 28081026424109277263⟩, ⟨false, 28081026424109277263⟩⟩ ⟨⟨false, 348115251300920994⟩, ⟨false, 348115251300920994⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S06G0B0.highPanels))) = []))))))
    supTailN20To24S06G0B0_fin

private theorem supTailN20To24S06G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5277737847327807077⟩ supTailN20To24S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S06G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S06G1_head :
    checkSupportHGroupHeader ⟨267, 80⟩ supTailN20To24S06G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S06G1B0_bds :
    computeSubcellBounds ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩ ⟨false, 5277737847327807077⟩
      ⟨64981, 100000⟩ ⟨1, 1⟩ supTailN20To24S06G1B0 =
      some (⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩, ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩, ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩, ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G1B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c
      ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S06G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨117, 640⟩, [(⟨false, 17953973798545268⟩, ⟨false, 157097084357416601⟩), (⟨false, 18514365272692842⟩, ⟨false, 155695110874015173⟩), (⟨false, 19050398132508007⟩, ⟨false, 154318583002130792⟩), (⟨false, 19562941423157434⟩, ⟨false, 152967245653762822⟩), (⟨false, 20052861740767295⟩, ⟨false, 151640378429560898⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G1B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c
      ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S06G1B0.lowPanels =
      [some ⟨⟨117, 640⟩, ⟨7, 20⟩, [(⟨false, 47886219807902993⟩, ⟨false, 38780676097813349⟩), (⟨false, 47187684425049942⟩, ⟨false, 36493895311392380⟩), (⟨false, 46410271382519472⟩, ⟨false, 34359128788860622⟩), (⟨false, 45567520201356973⟩, ⟨false, 32365075754740830⟩), (⟨false, 44671284853239175⟩, ⟨false, 30501357643657474⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G1B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c
      ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S06G1B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨5727, 8192⟩, [⟨false, 31820224552465408⟩, ⟨false, 28872315825336637⟩, ⟨false, 26202834818724136⟩, ⟨false, 23785107759340761⟩, ⟨false, 21595045956328990⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G1B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c
      ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S06G1B0.highPanels =
      [some ⟨⟨5727, 8192⟩, ⟨1023, 1024⟩, [⟨false, 22574465728906698⟩, ⟨false, 21745284085085775⟩, ⟨false, 20957793458690950⟩, ⟨false, 20210846613230003⟩, ⟨false, 19501115843183102⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S06G1B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨64981, 100000⟩ ⟨1, 1⟩ supTailN20To24S06G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨117, 640⟩, [(⟨false, 17953973798545268⟩, ⟨false, 157097084357416601⟩), (⟨false, 18514365272692842⟩, ⟨false, 155695110874015173⟩), (⟨false, 19050398132508007⟩, ⟨false, 154318583002130792⟩), (⟨false, 19562941423157434⟩, ⟨false, 152967245653762822⟩), (⟨false, 20052861740767295⟩, ⟨false, 151640378429560898⟩)]⟩,
      some ⟨⟨117, 640⟩, ⟨7, 20⟩, [(⟨false, 47886219807902993⟩, ⟨false, 38780676097813349⟩), (⟨false, 47187684425049942⟩, ⟨false, 36493895311392380⟩), (⟨false, 46410271382519472⟩, ⟨false, 34359128788860622⟩), (⟨false, 45567520201356973⟩, ⟨false, 32365075754740830⟩), (⟨false, 44671284853239175⟩, ⟨false, 30501357643657474⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨5727, 8192⟩, [⟨false, 31820224552465408⟩, ⟨false, 28872315825336637⟩, ⟨false, 26202834818724136⟩, ⟨false, 23785107759340761⟩, ⟨false, 21595045956328990⟩]⟩,
      some ⟨⟨5727, 8192⟩, ⟨1023, 1024⟩, [⟨false, 22574465728906698⟩, ⟨false, 21745284085085775⟩, ⟨false, 20957793458690950⟩, ⟨false, 20210846613230003⟩, ⟨false, 19501115843183102⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S06G1B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5277737847327807077⟩ ⟨64981, 100000⟩ ⟨1, 1⟩ supTailN20To24S06G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S06G1B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S06G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S06G1B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S06G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S06G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 629039732737180266⟩, ⟨false, 629039732737180266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S06G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S06G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S06G1B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S06G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S06G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ supTailN20To24S06G1B0.c ⟨⟨false, 4950008975947437803⟩, ⟨false, 4950008975947437803⟩⟩ ⟨⟨false, 29991192690982706335⟩, ⟨false, 29991192690982706335⟩⟩ ⟨⟨false, 343207220769983065⟩, ⟨false, 343207220769983065⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S06G1B0.highPanels))) = []))))))
    supTailN20To24S06G1B0_fin

private theorem supTailN20To24S06G1_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨61, 20⟩ ⟨267, 80⟩ ⟨367, 40⟩ ⟨518651783, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5277737847327807077⟩ supTailN20To24S06G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S06G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S06G1B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S06G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip06_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip06_head supTailN20To24Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S06G0, supTailN20To24S06G1] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S06G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN20To24S06G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN20To24Strip07_dbase :
    computeStripDBaseHi supTailN20To24Strip07.rhoLo supTailN20To24Strip07.rhoHi supTailN20To24Strip07.R
      supTailN20To24Strip07.bRhoHiHi supTailN20To24Strip07.bRhoLoHi supTailN20To24Strip07.sRhoLo = some ⟨false, 5631435108050287264⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip07_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip07 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S07G0_head :
    checkSupportHGroupHeader ⟨29, 8⟩ supTailN20To24S07G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S07G0B0_bds :
    computeSubcellBounds ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ ⟨486446769, 1000000000⟩ ⟨false, 5631435108050287264⟩
      ⟨13793, 50000⟩ ⟨1, 1⟩ supTailN20To24S07G0B0 =
      some (⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩, ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩, ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩, ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S07G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c
      ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 36198282191687558⟩, ⟨false, 189356028180032324⟩), (⟨false, 36982114740932170⟩, ⟨false, 186956292044381231⟩), (⟨false, 37704749717565285⟩, ⟨false, 184623043255829193⟩), (⟨false, 38369229903007665⟩, ⟨false, 182353921999994024⟩), (⟨false, 38979063460656483⟩, ⟨false, 180146662700295379⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S07G0B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c
      ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S07G0B0.lowPanels =
      [some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 35101088835049343⟩, ⟨false, 18483262960673670⟩), (⟨false, 34507705590125079⟩, ⟨false, 17118537638306027⟩), (⟨false, 33856114646643593⟩, ⟨false, 15858997941845348⟩), (⟨false, 33156708876955667⟩, ⟨false, 14696206226311017⟩), (⟨false, 32418694305106359⟩, ⟨false, 13622426232628631⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S07G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c
      ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S07G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨3721, 4608⟩, [⟨false, 50849620482510294⟩, ⟨false, 47062477966902367⟩, ⟨false, 43570183194280803⟩, ⟨false, 40349079048783522⟩, ⟨false, 37377447050410660⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S07G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c
      ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S07G0B0.highPanels =
      [some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14572031550306315⟩, ⟨false, 14303547457034037⟩, ⟨false, 14041396798889032⟩, ⟨false, 13785412452563235⟩, ⟨false, 13535431976802659⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ ⟨486446769, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨13793, 50000⟩ ⟨1, 1⟩ supTailN20To24S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6461, 25600⟩, [(⟨false, 36198282191687558⟩, ⟨false, 189356028180032324⟩), (⟨false, 36982114740932170⟩, ⟨false, 186956292044381231⟩), (⟨false, 37704749717565285⟩, ⟨false, 184623043255829193⟩), (⟨false, 38369229903007665⟩, ⟨false, 182353921999994024⟩), (⟨false, 38979063460656483⟩, ⟨false, 180146662700295379⟩)]⟩,
      some ⟨⟨6461, 25600⟩, ⟨9, 25⟩, [(⟨false, 35101088835049343⟩, ⟨false, 18483262960673670⟩), (⟨false, 34507705590125079⟩, ⟨false, 17118537638306027⟩), (⟨false, 33856114646643593⟩, ⟨false, 15858997941845348⟩), (⟨false, 33156708876955667⟩, ⟨false, 14696206226311017⟩), (⟨false, 32418694305106359⟩, ⟨false, 13622426232628631⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨3721, 4608⟩, [⟨false, 50849620482510294⟩, ⟨false, 47062477966902367⟩, ⟨false, 43570183194280803⟩, ⟨false, 40349079048783522⟩, ⟨false, 37377447050410660⟩]⟩,
      some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14572031550306315⟩, ⟨false, 14303547457034037⟩, ⟨false, 14041396798889032⟩, ⟨false, 13785412452563235⟩, ⟨false, 13535431976802659⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S07G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ ⟨486446769, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5631435108050287264⟩ ⟨13793, 50000⟩ ⟨1, 1⟩ supTailN20To24S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S07G0B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S07G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S07G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 690256610923695266⟩, ⟨false, 690256610923695266⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S07G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S07G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ supTailN20To24S07G0B0.c ⟨⟨false, 5332261958806667264⟩, ⟨false, 5332261958806667264⟩⟩ ⟨⟨false, 35273949783859332946⟩, ⟨false, 35273949783859332946⟩⟩ ⟨⟨false, 413258133376859261⟩, ⟨false, 413258133376859261⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S07G0B0.highPanels))) = []))))))
    supTailN20To24S07G0B0_fin

private theorem supTailN20To24S07G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨267, 80⟩ ⟨29, 8⟩ ⟨39, 4⟩ ⟨486446769, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5631435108050287264⟩ supTailN20To24S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S07G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S07G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip07_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip07_head supTailN20To24Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S07G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip08_dbase :
    computeStripDBaseHi supTailN20To24Strip08.rhoLo supTailN20To24Strip08.rhoHi supTailN20To24Strip08.R
      supTailN20To24Strip08.bRhoHiHi supTailN20To24Strip08.bRhoLoHi supTailN20To24Strip08.sRhoLo = some ⟨false, 5987270895630412579⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip08_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip08 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S08G0_head :
    checkSupportHGroupHeader ⟨313, 80⟩ supTailN20To24S08G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S08G0B0_bds :
    computeSubcellBounds ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ ⟨893848, 1953125⟩ ⟨false, 5987270895630412579⟩
      ⟨25559, 100000⟩ ⟨1, 1⟩ supTailN20To24S08G0B0 =
      some (⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩, ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩, ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩, ⟨⟨false, 746640007514777878⟩, ⟨false, 746640007514777878⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S08G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c
      ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 746640007514777878⟩, ⟨false, 746640007514777878⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 77017944410192462⟩, ⟨false, 221130038767553719⟩), (⟨false, 77664703351470386⟩, ⟨false, 217323138045267812⟩), (⟨false, 78181155586040749⟩, ⟨false, 213679673550342901⟩), (⟨false, 78580438657868380⟩, ⟨false, 210190108082688147⟩), (⟨false, 78874537855644940⟩, ⟨false, 206845550378747111⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S08G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c
      ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S08G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1705, 2048⟩, [⟨false, 60585738361892549⟩, ⟨false, 56591066048512602⟩, ⟨false, 52872203348068808⟩, ⟨false, 49409531444933823⟩, ⟨false, 46184917750897471⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S08G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c
      ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S08G0B0.highPanels =
      [some ⟨⟨1705, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11573072227836582⟩, ⟨false, 11383549094413679⟩, ⟨false, 11197764805808682⟩, ⟨false, 11015638381456951⟩, ⟨false, 10837090686979458⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ ⟨893848, 1953125⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨25559, 100000⟩ ⟨1, 1⟩ supTailN20To24S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 77017944410192462⟩, ⟨false, 221130038767553719⟩), (⟨false, 77664703351470386⟩, ⟨false, 217323138045267812⟩), (⟨false, 78181155586040749⟩, ⟨false, 213679673550342901⟩), (⟨false, 78580438657868380⟩, ⟨false, 210190108082688147⟩), (⟨false, 78874537855644940⟩, ⟨false, 206845550378747111⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1705, 2048⟩, [⟨false, 60585738361892549⟩, ⟨false, 56591066048512602⟩, ⟨false, 52872203348068808⟩, ⟨false, 49409531444933823⟩, ⟨false, 46184917750897471⟩]⟩,
      some ⟨⟨1705, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11573072227836582⟩, ⟨false, 11383549094413679⟩, ⟨false, 11197764805808682⟩, ⟨false, 11015638381456951⟩, ⟨false, 10837090686979458⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S08G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ ⟨893848, 1953125⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5987270895630412579⟩ ⟨25559, 100000⟩ ⟨1, 1⟩ supTailN20To24S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S08G0B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 746640007514777878⟩, ⟨false, 746640007514777878⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S08G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 746640007514777878⟩, ⟨false, 746640007514777878⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S08G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S08G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ supTailN20To24S08G0B0.c ⟨⟨false, 5663726891381135770⟩, ⟨false, 5663726891381135770⟩⟩ ⟨⟨false, 40937447692580205522⟩, ⟨false, 40937447692580205522⟩⟩ ⟨⟨false, 483529276359337718⟩, ⟨false, 483529276359337718⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S08G0B0.highPanels))) = []))))))
    supTailN20To24S08G0B0_fin

private theorem supTailN20To24S08G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨29, 8⟩ ⟨313, 80⟩ ⟨413, 40⟩ ⟨893848, 1953125⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5987270895630412579⟩ supTailN20To24S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S08G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S08G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip08_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip08_head supTailN20To24Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S08G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip09_dbase :
    computeStripDBaseHi supTailN20To24Strip09.rhoLo supTailN20To24Strip09.rhoHi supTailN20To24Strip09.R
      supTailN20To24Strip09.bRhoHiHi supTailN20To24Strip09.bRhoLoHi supTailN20To24Strip09.sRhoLo = some ⟨false, 6344906778273818760⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip09_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip09 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S09G0_head :
    checkSupportHGroupHeader ⟨21, 5⟩ supTailN20To24S09G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S09G0B0_bds :
    computeSubcellBounds ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩ ⟨false, 6344906778273818760⟩
      ⟨23809, 100000⟩ ⟨1, 1⟩ supTailN20To24S09G0B0 =
      some (⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩, ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩, ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩, ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S09G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c
      ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 78284591323000441⟩, ⟨false, 226362414592983787⟩), (⟨false, 79389675129325085⟩, ⟨false, 222705454114139497⟩), (⟨false, 80363898195044801⟩, ⟨false, 219192012432715354⟩), (⟨false, 81218532356761484⟩, ⟨false, 215814559909725858⟩), (⟨false, 81963920599049017⟩, ⟨false, 212566021259448558⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S09G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c
      ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S09G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨207, 256⟩, [⟨false, 72077963177055834⟩, ⟨false, 67795771451120960⟩, ⟨false, 63777837060979035⟩, ⟨false, 60007416887800257⟩, ⟨false, 56468848857388368⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S09G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c
      ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S09G0B0.highPanels =
      [some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 15511545379259471⟩, ⟨false, 15276100801627052⟩, ⟨false, 15045149568601756⟩, ⟨false, 14818596385340854⟩, ⟨false, 14596348096222346⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨23809, 100000⟩ ⟨1, 1⟩ supTailN20To24S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 78284591323000441⟩, ⟨false, 226362414592983787⟩), (⟨false, 79389675129325085⟩, ⟨false, 222705454114139497⟩), (⟨false, 80363898195044801⟩, ⟨false, 219192012432715354⟩), (⟨false, 81218532356761484⟩, ⟨false, 215814559909725858⟩), (⟨false, 81963920599049017⟩, ⟨false, 212566021259448558⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨207, 256⟩, [⟨false, 72077963177055834⟩, ⟨false, 67795771451120960⟩, ⟨false, 63777837060979035⟩, ⟨false, 60007416887800257⟩, ⟨false, 56468848857388368⟩]⟩,
      some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 15511545379259471⟩, ⟨false, 15276100801627052⟩, ⟨false, 15045149568601756⟩, ⟨false, 14818596385340854⟩, ⟨false, 14596348096222346⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S09G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6344906778273818760⟩ ⟨23809, 100000⟩ ⟨1, 1⟩ supTailN20To24S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S09G0B0_bds supTailN20To24Sl01_a0_eq supTailN20To24Sl01_endN_eq supTailN20To24Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S09G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S09G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S09G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN20To24S09G0B0.c ⟨⟨false, 5995191823955604276⟩, ⟨false, 5995191823955604276⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S09G0B0.highPanels))) = []))))))
    supTailN20To24S09G0B0_fin

private theorem supTailN20To24S09G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨313, 80⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6344906778273818760⟩ supTailN20To24S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S09G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S09G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip09_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip09_head supTailN20To24Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S09G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
