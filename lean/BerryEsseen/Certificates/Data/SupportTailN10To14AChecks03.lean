module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 03)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ASl03_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl03_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl03_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip05_dbase :
    computeStripDBaseHi supTailN10To14AStrip05.rhoLo supTailN10To14AStrip05.rhoHi supTailN10To14AStrip05.R
      supTailN10To14AStrip05.bRhoHiHi supTailN10To14AStrip05.bRhoLoHi supTailN10To14AStrip05.sRhoLo = some ⟨false, 4328823935043469093⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip05_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G0_head :
    checkSupportHGroupHeader ⟨333, 128⟩ supTailN10To14AS05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G0B0_bds :
    computeSubcellBounds ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩ ⟨false, 4328823935043469093⟩
      ⟨19219, 50000⟩ ⟨69219, 100000⟩ supTailN10To14AS05G0B0 =
      some (⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩, ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩, ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩, ⟨⟨false, 485463691845870576⟩, ⟨false, 485463691845870576⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c
      ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 485463691845870576⟩, ⟨false, 485463691845870576⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 76529722983668168⟩, ⟨false, 210082109271037975⟩), (⟨false, 77579416284299794⟩, ⟨false, 202762719969200258⟩), (⟨false, 78221652715178159⟩, ⟨false, 196078159455784210⟩), (⟨false, 78548623898885222⟩, ⟨false, 189954020382352267⟩), (⟨false, 78652832531485192⟩, ⟨false, 184325424175606349⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c
      ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨3731, 4608⟩, [⟨false, 45125502369775111⟩, ⟨false, 38283856119883152⟩, ⟨false, 32533942159426507⟩, ⟨false, 27695564232192949⟩, ⟨false, 23618968690575147⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c
      ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS05G0B0.highPanels =
      [some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 13966114128018481⟩, ⟨false, 13433068575757586⟩, ⟨false, 12925791915289975⟩, ⟨false, 12443808110093239⟩, ⟨false, 11985681158484831⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨19219, 50000⟩ ⟨69219, 100000⟩ supTailN10To14AS05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 76529722983668168⟩, ⟨false, 210082109271037975⟩), (⟨false, 77579416284299794⟩, ⟨false, 202762719969200258⟩), (⟨false, 78221652715178159⟩, ⟨false, 196078159455784210⟩), (⟨false, 78548623898885222⟩, ⟨false, 189954020382352267⟩), (⟨false, 78652832531485192⟩, ⟨false, 184325424175606349⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨3731, 4608⟩, [⟨false, 45125502369775111⟩, ⟨false, 38283856119883152⟩, ⟨false, 32533942159426507⟩, ⟨false, 27695564232192949⟩, ⟨false, 23618968690575147⟩]⟩,
      some ⟨⟨3731, 4608⟩, ⟨1023, 1024⟩, [⟨false, 13966114128018481⟩, ⟨false, 13433068575757586⟩, ⟨false, 12925791915289975⟩, ⟨false, 12443808110093239⟩, ⟨false, 11985681158484831⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ ⟨19219, 50000⟩ ⟨69219, 100000⟩ supTailN10To14AS05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS05G0B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 485463691845870576⟩, ⟨false, 485463691845870576⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 485463691845870576⟩, ⟨false, 485463691845870576⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS05G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G0B0.c ⟨⟨false, 3797438088102563745⟩, ⟨false, 3797438088102563745⟩⟩ ⟨⟨false, 16826647132863697056⟩, ⟨false, 16826647132863697056⟩⟩ ⟨⟨false, 204415474218246061⟩, ⟨false, 204415474218246061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS05G0B0.highPanels))) = []))))))
    supTailN10To14AS05G0B0_fin

private theorem supTailN10To14AS05G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ supTailN10To14AS05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS05G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS05G1_head :
    checkSupportHGroupHeader ⟨333, 128⟩ supTailN10To14AS05G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G1B0_bds :
    computeSubcellBounds ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩ ⟨false, 4328823935043469093⟩
      ⟨69219, 100000⟩ ⟨169219, 200000⟩ supTailN10To14AS05G1B0 =
      some (⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩, ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩, ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩, ⟨⟨false, 481880444410946020⟩, ⟨false, 481880444410946020⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c
      ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 481880444410946020⟩, ⟨false, 481880444410946020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 74352151959741528⟩, ⟨false, 218226335829368260⟩), (⟨false, 74970945018634927⟩, ⟨false, 210584311893807169⟩), (⟨false, 75174394826948423⟩, ⟨false, 203612442647396066⟩), (⟨false, 75057442001377481⟩, ⟨false, 197230859978156930⟩), (⟨false, 74727286546913347⟩, ⟨false, 191370201915889736⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c
      ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G1B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨467, 576⟩, [⟨false, 47067612646306771⟩, ⟨false, 40360578610371955⟩, ⟨false, 34656143138249705⟩, ⟨false, 29799200669416903⟩, ⟨false, 25659685077075561⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c
      ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS05G1B0.highPanels =
      [some ⟨⟨467, 576⟩, ⟨1023, 1024⟩, [⟨false, 14151012347228314⟩, ⟨false, 13639793121344644⟩, ⟨false, 13151726307567006⟩, ⟨false, 12685643970340441⟩, ⟨false, 12241060784057806⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨69219, 100000⟩ ⟨169219, 200000⟩ supTailN10To14AS05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 74352151959741528⟩, ⟨false, 218226335829368260⟩), (⟨false, 74970945018634927⟩, ⟨false, 210584311893807169⟩), (⟨false, 75174394826948423⟩, ⟨false, 203612442647396066⟩), (⟨false, 75057442001377481⟩, ⟨false, 197230859978156930⟩), (⟨false, 74727286546913347⟩, ⟨false, 191370201915889736⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨467, 576⟩, [⟨false, 47067612646306771⟩, ⟨false, 40360578610371955⟩, ⟨false, 34656143138249705⟩, ⟨false, 29799200669416903⟩, ⟨false, 25659685077075561⟩]⟩,
      some ⟨⟨467, 576⟩, ⟨1023, 1024⟩, [⟨false, 14151012347228314⟩, ⟨false, 13639793121344644⟩, ⟨false, 13151726307567006⟩, ⟨false, 12685643970340441⟩, ⟨false, 12241060784057806⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ ⟨69219, 100000⟩ ⟨169219, 200000⟩ supTailN10To14AS05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS05G1B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 481880444410946020⟩, ⟨false, 481880444410946020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS05G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 481880444410946020⟩, ⟨false, 481880444410946020⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS05G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS05G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G1B0.c ⟨⟨false, 3948039966273107320⟩, ⟨false, 3948039966273107320⟩⟩ ⟨⟨false, 18000336237803398409⟩, ⟨false, 18000336237803398409⟩⟩ ⟨⟨false, 201408995996544789⟩, ⟨false, 201408995996544789⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS05G1B0.highPanels))) = []))))))
    supTailN10To14AS05G1B0_fin

private theorem supTailN10To14AS05G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ supTailN10To14AS05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS05G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS05G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS05G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS05G2_head :
    checkSupportHGroupHeader ⟨333, 128⟩ supTailN10To14AS05G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G2B0_bds :
    computeSubcellBounds ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩ ⟨false, 4328823935043469093⟩
      ⟨169219, 200000⟩ ⟨1, 1⟩ supTailN10To14AS05G2B0 =
      some (⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩, ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩, ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩, ⟨⟨false, 472723229391322662⟩, ⟨false, 472723229391322662⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c
      ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 472723229391322662⟩, ⟨false, 472723229391322662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 70682937805875316⟩, ⟨false, 220446448204361901⟩), (⟨false, 71290790425477755⟩, ⟨false, 212807759287151764⟩), (⟨false, 71485477619067469⟩, ⟨false, 205828291384798248⟩), (⟨false, 71357336575487788⟩, ⟨false, 199431087743421651⟩), (⟨false, 70994785540327283⟩, ⟨false, 193549102168045051⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c
      ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS05G2B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨867, 1024⟩, [⟨false, 55423726873437014⟩, ⟨false, 48270603069555710⟩, ⟨false, 42118714697966470⟩, ⟨false, 36820565677524414⟩, ⟨false, 32251855320381767⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c
      ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS05G2B0.highPanels =
      [some ⟨⟨867, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10624697065777516⟩, ⟨false, 10371060051718502⟩, ⟨false, 10124954431473921⟩, ⟨false, 9886133340751118⟩, ⟨false, 9654358432597275⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS05G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨169219, 200000⟩ ⟨1, 1⟩ supTailN10To14AS05G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 70682937805875316⟩, ⟨false, 220446448204361901⟩), (⟨false, 71290790425477755⟩, ⟨false, 212807759287151764⟩), (⟨false, 71485477619067469⟩, ⟨false, 205828291384798248⟩), (⟨false, 71357336575487788⟩, ⟨false, 199431087743421651⟩), (⟨false, 70994785540327283⟩, ⟨false, 193549102168045051⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨867, 1024⟩, [⟨false, 55423726873437014⟩, ⟨false, 48270603069555710⟩, ⟨false, 42118714697966470⟩, ⟨false, 36820565677524414⟩, ⟨false, 32251855320381767⟩]⟩,
      some ⟨⟨867, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10624697065777516⟩, ⟨false, 10371060051718502⟩, ⟨false, 10124954431473921⟩, ⟨false, 9886133340751118⟩, ⟨false, 9654358432597275⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS05G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ ⟨169219, 200000⟩ ⟨1, 1⟩ supTailN10To14AS05G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS05G2B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 472723229391322662⟩, ⟨false, 472723229391322662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS05G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 472723229391322662⟩, ⟨false, 472723229391322662⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS05G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS05G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS05G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS05G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ supTailN10To14AS05G2B0.c ⟨⟨false, 4033466807239092225⟩, ⟨false, 4033466807239092225⟩⟩ ⟨⟨false, 18202543085700546356⟩, ⟨false, 18202543085700546356⟩⟩ ⟨⟨false, 193826943736611726⟩, ⟨false, 193826943736611726⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS05G2B0.highPanels))) = []))))))
    supTailN10To14AS05G2B0_fin

private theorem supTailN10To14AS05G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨393, 160⟩ ⟨333, 128⟩ ⟨493, 64⟩ ⟨31034241, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4328823935043469093⟩ supTailN10To14AS05G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS05G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS05G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS05G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip05_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip05_head supTailN10To14AStrip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS05G0, supTailN10To14AS05G1, supTailN10To14AS05G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS05G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS05G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN10To14AStrip06_dbase :
    computeStripDBaseHi supTailN10To14AStrip06.rhoLo supTailN10To14AStrip06.rhoHi supTailN10To14AStrip06.R
      supTailN10To14AStrip06.bRhoHiHi supTailN10To14AStrip06.bRhoLoHi supTailN10To14AStrip06.sRhoLo = some ⟨false, 4503768070936623102⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip06_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS06G0_head :
    checkSupportHGroupHeader ⟨879, 320⟩ supTailN10To14AS06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS06G0B0_bds :
    computeSubcellBounds ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ ⟨298970167, 500000000⟩ ⟨false, 4503768070936623102⟩
      ⟨7281, 20000⟩ ⟨1, 1⟩ supTailN10To14AS06G0B0 =
      some (⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩, ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩, ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩, ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS06G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c
      ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨633, 3200⟩, [(⟨false, 15792359640436052⟩, ⟨false, 175754701993513071⟩), (⟨false, 16878462467349951⟩, ⟨false, 173216782738555344⟩), (⟨false, 17893761927465694⟩, ⟨false, 170751909059525087⟩), (⟨false, 18842200763551211⟩, ⟨false, 168357474865171255⟩), (⟨false, 19727551185162303⟩, ⟨false, 166031155019890307⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS06G0B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c
      ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS06G0B0.lowPanels =
      [some ⟨⟨633, 3200⟩, ⟨19, 50⟩, [(⟨false, 51178779613710995⟩, ⟨false, 53837186609881115⟩), (⟨false, 50783765011893510⟩, ⟨false, 48771952269823068⟩), (⟨false, 50020060028989167⟩, ⟨false, 44242704217743745⟩), (⟨false, 48970061550325177⟩, ⟨false, 40186409895319249⟩), (⟨false, 47702140801767645⟩, ⟨false, 36548112515174974⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS06G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c
      ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS06G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨3347, 4608⟩, [⟨false, 52840572403063153⟩, ⟨false, 46106875560305113⟩, ⟨false, 40244618592089301⟩, ⟨false, 35139710328393345⟩, ⟨false, 30693136893550551⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS06G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c
      ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS06G0B0.highPanels =
      [some ⟨⟨3347, 4608⟩, ⟨1023, 1024⟩, [⟨false, 26956468163836423⟩, ⟨false, 25763833451001142⟩, ⟨false, 24641604665585450⟩, ⟨false, 23585935421528622⟩, ⟨false, 22591997136279823⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ ⟨298970167, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨7281, 20000⟩ ⟨1, 1⟩ supTailN10To14AS06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨633, 3200⟩, [(⟨false, 15792359640436052⟩, ⟨false, 175754701993513071⟩), (⟨false, 16878462467349951⟩, ⟨false, 173216782738555344⟩), (⟨false, 17893761927465694⟩, ⟨false, 170751909059525087⟩), (⟨false, 18842200763551211⟩, ⟨false, 168357474865171255⟩), (⟨false, 19727551185162303⟩, ⟨false, 166031155019890307⟩)]⟩,
      some ⟨⟨633, 3200⟩, ⟨19, 50⟩, [(⟨false, 51178779613710995⟩, ⟨false, 53837186609881115⟩), (⟨false, 50783765011893510⟩, ⟨false, 48771952269823068⟩), (⟨false, 50020060028989167⟩, ⟨false, 44242704217743745⟩), (⟨false, 48970061550325177⟩, ⟨false, 40186409895319249⟩), (⟨false, 47702140801767645⟩, ⟨false, 36548112515174974⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨3347, 4608⟩, [⟨false, 52840572403063153⟩, ⟨false, 46106875560305113⟩, ⟨false, 40244618592089301⟩, ⟨false, 35139710328393345⟩, ⟨false, 30693136893550551⟩]⟩,
      some ⟨⟨3347, 4608⟩, ⟨1023, 1024⟩, [⟨false, 26956468163836423⟩, ⟨false, 25763833451001142⟩, ⟨false, 24641604665585450⟩, ⟨false, 23585935421528622⟩, ⟨false, 22591997136279823⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS06G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ ⟨298970167, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4503768070936623102⟩ ⟨7281, 20000⟩ ⟨1, 1⟩ supTailN10To14AS06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS06G0B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS06G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS06G0B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS06G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS06G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 515164784698748983⟩, ⟨false, 515164784698748983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS06G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS06G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS06G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ supTailN10To14AS06G0B0.c ⟨⟨false, 4319852762573779764⟩, ⟨false, 4319852762573779764⟩⟩ ⟨⟨false, 20332705769174315155⟩, ⟨false, 20332705769174315155⟩⟩ ⟨⟨false, 230193256291294149⟩, ⟨false, 230193256291294149⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS06G0B0.highPanels))) = []))))))
    supTailN10To14AS06G0B0_fin

private theorem supTailN10To14AS06G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨333, 128⟩ ⟨879, 320⟩ ⟨1279, 160⟩ ⟨298970167, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4503768070936623102⟩ supTailN10To14AS06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS06G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip06_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip06_head supTailN10To14AStrip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS06G0] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS06G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN10To14AStrip07_dbase :
    computeStripDBaseHi supTailN10To14AStrip07.rhoLo supTailN10To14AStrip07.rhoHi supTailN10To14AStrip07.R
      supTailN10To14AStrip07.bRhoHiHi supTailN10To14AStrip07.bRhoLoHi supTailN10To14AStrip07.sRhoLo = some ⟨false, 4912632050911621125⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip07_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip07 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G0_head :
    checkSupportHGroupHeader ⟨243, 80⟩ supTailN10To14AS07G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G0B0_bds :
    computeSubcellBounds ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩ ⟨false, 4912632050911621125⟩
      ⟨32921, 100000⟩ ⟨132921, 200000⟩ supTailN10To14AS07G0B0 =
      some (⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩, ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩, ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩, ⟨⟨false, 573787795259455508⟩, ⟨false, 573787795259455508⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c
      ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 573787795259455508⟩, ⟨false, 573787795259455508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 77442984167028176⟩, ⟨false, 227415908212672181⟩), (⟨false, 79481964114908884⟩, ⟨false, 220261688015476975⟩), (⟨false, 81047914499478908⟩, ⟨false, 213645578462815589⟩), (⟨false, 82219891910693566⟩, ⟨false, 207513838084889406⟩), (⟨false, 83065350179144851⟩, ⟨false, 201818879719830385⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c
      ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨207, 256⟩, [⟨false, 67290501321062211⟩, ⟨false, 59186152979178916⟩, ⟨false, 52100142255750772⟩, ⟨false, 45901577841711953⟩, ⟨false, 40475680614310235⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c
      ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G0B0.highPanels =
      [some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 15471870359446754⟩, ⟨false, 15003543914315938⟩, ⟨false, 14553077780523751⟩, ⟨false, 14119714255590212⟩, ⟨false, 13702729678777877⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨32921, 100000⟩ ⟨132921, 200000⟩ supTailN10To14AS07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 77442984167028176⟩, ⟨false, 227415908212672181⟩), (⟨false, 79481964114908884⟩, ⟨false, 220261688015476975⟩), (⟨false, 81047914499478908⟩, ⟨false, 213645578462815589⟩), (⟨false, 82219891910693566⟩, ⟨false, 207513838084889406⟩), (⟨false, 83065350179144851⟩, ⟨false, 201818879719830385⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨207, 256⟩, [⟨false, 67290501321062211⟩, ⟨false, 59186152979178916⟩, ⟨false, 52100142255750772⟩, ⟨false, 45901577841711953⟩, ⟨false, 40475680614310235⟩]⟩,
      some ⟨⟨207, 256⟩, ⟨1023, 1024⟩, [⟨false, 15471870359446754⟩, ⟨false, 15003543914315938⟩, ⟨false, 14553077780523751⟩, ⟨false, 14119714255590212⟩, ⟨false, 13702729678777877⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ ⟨32921, 100000⟩ ⟨132921, 200000⟩ supTailN10To14AS07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS07G0B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 573787795259455508⟩, ⟨false, 573787795259455508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 573787795259455508⟩, ⟨false, 573787795259455508⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS07G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G0B0.c ⟨⟨false, 4268236466812531225⟩, ⟨false, 4268236466812531225⟩⟩ ⟨⟨false, 23193000954106169397⟩, ⟨false, 23193000954106169397⟩⟩ ⟨⟨false, 285563616146597102⟩, ⟨false, 285563616146597102⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G0B0.highPanels))) = []))))))
    supTailN10To14AS07G0B0_fin

private theorem supTailN10To14AS07G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ supTailN10To14AS07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS07G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS07G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS07G1_head :
    checkSupportHGroupHeader ⟨243, 80⟩ supTailN10To14AS07G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G1B0_bds :
    computeSubcellBounds ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩ ⟨false, 4912632050911621125⟩
      ⟨132921, 200000⟩ ⟨332921, 400000⟩ supTailN10To14AS07G1B0 =
      some (⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩, ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩, ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩, ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c
      ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 38923299399026461⟩, ⟨false, 215531005607344966⟩), (⟨false, 40808196143512184⟩, ⟨false, 210649921211907797⟩), (⟨false, 42453140412053735⟩, ⟨false, 206006872636164706⟩), (⟨false, 43880953291372466⟩, ⟨false, 201586761700331917⟩), (⟨false, 45112485458514323⟩, ⟨false, 197375913304080714⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G1B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c
      ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G1B0.lowPanels =
      [some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 29957704678289148⟩, ⟨false, 20111971110075754⟩), (⟨false, 29623544999765819⟩, ⟨false, 17717136355520954⟩), (⟨false, 29066499340535033⟩, ⟨false, 15615347589731115⟩), (⟨false, 28337152687868667⟩, ⟨false, 13769899958935026⟩), (⟨false, 27477648548442227⟩, ⟨false, 12148778549624958⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c
      ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨7835, 9216⟩, [⟨false, 75741691806057665⟩, ⟨false, 67494985159087895⟩, ⟨false, 60202507829313202⟩, ⟨false, 53749856535241251⟩, ⟨false, 48037024594072865⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c
      ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G1B0.highPanels =
      [some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10309163765154215⟩, ⟨false, 10076929204679186⟩, ⟨false, 9850969257908674⟩, ⟨false, 9631098381686620⟩, ⟨false, 9417136795803932⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨132921, 200000⟩ ⟨332921, 400000⟩ supTailN10To14AS07G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1801, 6400⟩, [(⟨false, 38923299399026461⟩, ⟨false, 215531005607344966⟩), (⟨false, 40808196143512184⟩, ⟨false, 210649921211907797⟩), (⟨false, 42453140412053735⟩, ⟨false, 206006872636164706⟩), (⟨false, 43880953291372466⟩, ⟨false, 201586761700331917⟩), (⟨false, 45112485458514323⟩, ⟨false, 197375913304080714⟩)]⟩,
      some ⟨⟨1801, 6400⟩, ⟨37, 100⟩, [(⟨false, 29957704678289148⟩, ⟨false, 20111971110075754⟩), (⟨false, 29623544999765819⟩, ⟨false, 17717136355520954⟩), (⟨false, 29066499340535033⟩, ⟨false, 15615347589731115⟩), (⟨false, 28337152687868667⟩, ⟨false, 13769899958935026⟩), (⟨false, 27477648548442227⟩, ⟨false, 12148778549624958⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨7835, 9216⟩, [⟨false, 75741691806057665⟩, ⟨false, 67494985159087895⟩, ⟨false, 60202507829313202⟩, ⟨false, 53749856535241251⟩, ⟨false, 48037024594072865⟩]⟩,
      some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10309163765154215⟩, ⟨false, 10076929204679186⟩, ⟨false, 9850969257908674⟩, ⟨false, 9631098381686620⟩, ⟨false, 9417136795803932⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ ⟨132921, 200000⟩ ⟨332921, 400000⟩ supTailN10To14AS07G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS07G1B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G1B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 569524112748815654⟩, ⟨false, 569524112748815654⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G1B0.c ⟨⟨false, 4425641431101388691⟩, ⟨false, 4425641431101388691⟩⟩ ⟨⟨false, 24599557275633914355⟩, ⟨false, 24599557275633914355⟩⟩ ⟨⟨false, 281335471414364481⟩, ⟨false, 281335471414364481⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G1B0.highPanels))) = []))))))
    supTailN10To14AS07G1B0_fin

private theorem supTailN10To14AS07G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ supTailN10To14AS07G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS07G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS07G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS07G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS07G2_head :
    checkSupportHGroupHeader ⟨243, 80⟩ supTailN10To14AS07G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G2B0_bds :
    computeSubcellBounds ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩ ⟨false, 4912632050911621125⟩
      ⟨332921, 400000⟩ ⟨732921, 800000⟩ supTailN10To14AS07G2B0 =
      some (⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩, ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩, ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩, ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c
      ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 53550881274778969⟩, ⟨false, 227591074477520905⟩), (⟨false, 55473599735810800⟩, ⟨false, 221425144889893967⟩), (⟨false, 57041536075547314⟩, ⟨false, 215636157866851250⟩), (⟨false, 58298859950751872⟩, ⟨false, 210193880947627637⟩), (⟨false, 59284698439530360⟩, ⟨false, 205071161756128752⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G2B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c
      ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G2B0.lowPanels =
      [some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 14992623677908242⟩, ⟨false, 8060214069296896⟩), (⟨false, 14642163616804825⟩, ⟨false, 6951068525002825⟩), (⟨false, 14188332920278867⟩, ⟨false, 5996057389943783⟩), (⟨false, 13659623553257918⟩, ⟨false, 5173610102530701⟩), (⟨false, 13079215687366961⟩, ⟨false, 4465189036202566⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c
      ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨7835, 9216⟩, [⟨false, 75797755638721840⟩, ⟨false, 67550222598553907⟩, ⟨false, 60256541789912882⟩, ⟨false, 53802406328531442⟩, ⟨false, 48087876511091139⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c
      ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G2B0.highPanels =
      [some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10316527385287425⟩, ⟨false, 10084827618095417⟩, ⟨false, 9859372044905838⟩, ⟨false, 9639976475350880⟩, ⟨false, 9426462426019766⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨332921, 400000⟩ ⟨732921, 800000⟩ supTailN10To14AS07G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4169, 12800⟩, [(⟨false, 53550881274778969⟩, ⟨false, 227591074477520905⟩), (⟨false, 55473599735810800⟩, ⟨false, 221425144889893967⟩), (⟨false, 57041536075547314⟩, ⟨false, 215636157866851250⟩), (⟨false, 58298859950751872⟩, ⟨false, 210193880947627637⟩), (⟨false, 59284698439530360⟩, ⟨false, 205071161756128752⟩)]⟩,
      some ⟨⟨4169, 12800⟩, ⟨37, 100⟩, [(⟨false, 14992623677908242⟩, ⟨false, 8060214069296896⟩), (⟨false, 14642163616804825⟩, ⟨false, 6951068525002825⟩), (⟨false, 14188332920278867⟩, ⟨false, 5996057389943783⟩), (⟨false, 13659623553257918⟩, ⟨false, 5173610102530701⟩), (⟨false, 13079215687366961⟩, ⟨false, 4465189036202566⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨7835, 9216⟩, [⟨false, 75797755638721840⟩, ⟨false, 67550222598553907⟩, ⟨false, 60256541789912882⟩, ⟨false, 53802406328531442⟩, ⟨false, 48087876511091139⟩]⟩,
      some ⟨⟨7835, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10316527385287425⟩, ⟨false, 10084827618095417⟩, ⟨false, 9859372044905838⟩, ⟨false, 9639976475350880⟩, ⟨false, 9426462426019766⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ ⟨332921, 400000⟩ ⟨732921, 800000⟩ supTailN10To14AS07G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS07G2B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G2B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 561327908871110052⟩, ⟨false, 561327908871110052⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G2B0.c ⟨⟨false, 4426627137369209937⟩, ⟨false, 4426627137369209937⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 273296161116415677⟩, ⟨false, 273296161116415677⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G2B0.highPanels))) = []))))))
    supTailN10To14AS07G2B0_fin

private theorem supTailN10To14AS07G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ supTailN10To14AS07G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS07G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS07G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS07G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS07G3_head :
    checkSupportHGroupHeader ⟨243, 80⟩ supTailN10To14AS07G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G3B0_bds :
    computeSubcellBounds ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩ ⟨false, 4912632050911621125⟩
      ⟨732921, 800000⟩ ⟨1, 1⟩ supTailN10To14AS07G3B0 =
      some (⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩, ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩, ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩, ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G3B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c
      ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨623, 2560⟩, [(⟨false, 25513836357730958⟩, ⟨false, 202335048868670046⟩), (⟨false, 27049559811390038⟩, ⟨false, 198689015184736148⟩), (⟨false, 28449415339848161⟩, ⟨false, 195178458900383481⟩), (⟨false, 29723135441843576⟩, ⟨false, 191796913593495684⟩), (⟨false, 30879820353687488⟩, ⟨false, 188538441492872889⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G3B0_low1 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c
      ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G3B0.lowPanels =
      [some ⟨⟨623, 2560⟩, ⟨19, 50⟩, [(⟨false, 42689560648890229⟩, ⟨false, 37095012547563481⟩), (⟨false, 42513191171490128⟩, ⟨false, 33278245145418340⟩), (⟨false, 42010068118241903⟩, ⟨false, 29877381106318488⟩), (⟨false, 41249072481737304⟩, ⟨false, 26844574366825561⟩), (⟨false, 40287932006180524⟩, ⟨false, 24137756635223886⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G3B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c
      ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS07G3B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨2617, 3072⟩, [⟨false, 74236890683910496⟩, ⟨false, 66258009677095051⟩, ⟨false, 59188626178765048⟩, ⟨false, 52921507743119583⟩, ⟨false, 47362333880806011⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G3B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c
      ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS07G3B0.highPanels =
      [some ⟨⟨2617, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10007825483277720⟩, ⟨false, 9776164262136077⟩, ⟨false, 9550853200537007⟩, ⟨false, 9331702385676445⟩, ⟨false, 9118527866400732⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS07G3B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨732921, 800000⟩ ⟨1, 1⟩ supTailN10To14AS07G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨623, 2560⟩, [(⟨false, 25513836357730958⟩, ⟨false, 202335048868670046⟩), (⟨false, 27049559811390038⟩, ⟨false, 198689015184736148⟩), (⟨false, 28449415339848161⟩, ⟨false, 195178458900383481⟩), (⟨false, 29723135441843576⟩, ⟨false, 191796913593495684⟩), (⟨false, 30879820353687488⟩, ⟨false, 188538441492872889⟩)]⟩,
      some ⟨⟨623, 2560⟩, ⟨19, 50⟩, [(⟨false, 42689560648890229⟩, ⟨false, 37095012547563481⟩), (⟨false, 42513191171490128⟩, ⟨false, 33278245145418340⟩), (⟨false, 42010068118241903⟩, ⟨false, 29877381106318488⟩), (⟨false, 41249072481737304⟩, ⟨false, 26844574366825561⟩), (⟨false, 40287932006180524⟩, ⟨false, 24137756635223886⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨2617, 3072⟩, [⟨false, 74236890683910496⟩, ⟨false, 66258009677095051⟩, ⟨false, 59188626178765048⟩, ⟨false, 52921507743119583⟩, ⟨false, 47362333880806011⟩]⟩,
      some ⟨⟨2617, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10007825483277720⟩, ⟨false, 9776164262136077⟩, ⟨false, 9550853200537007⟩, ⟨false, 9331702385676445⟩, ⟨false, 9118527866400732⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS07G3B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ ⟨732921, 800000⟩ ⟨1, 1⟩ supTailN10To14AS07G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS07G3B0_bds supTailN10To14ASl03_a0_eq supTailN10To14ASl03_endN_eq supTailN10To14ASl03_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G3B0_low0 (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G3B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS07G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 556485310192463755⟩, ⟨false, 556485310192463755⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS07G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G3B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS07G3B0.highPanels)) (congrArg₂ List.append supTailN10To14AS07G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ supTailN10To14AS07G3B0.c ⟨⟨false, 4472619674931686481⟩, ⟨false, 4472619674931686481⟩⟩ ⟨⟨false, 24884590858990133498⟩, ⟨false, 24884590858990133498⟩⟩ ⟨⟨false, 268601027236111716⟩, ⟨false, 268601027236111716⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS07G3B0.highPanels))) = []))))))
    supTailN10To14AS07G3B0_fin

private theorem supTailN10To14AS07G3_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨879, 320⟩ ⟨243, 80⟩ ⟨343, 40⟩ ⟨278242651, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4912632050911621125⟩ supTailN10To14AS07G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS07G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS07G3B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS07G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip07_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip07 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip07_head supTailN10To14AStrip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS07G0, supTailN10To14AS07G1, supTailN10To14AS07G2, supTailN10To14AS07G3] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS07G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS07G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS07G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN10To14AS07G3_ok
        | tail _ hgrp =>
          nomatch hgrp

end BerryEsseen
