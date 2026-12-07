module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN15To19Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 00)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN15To19Sl00_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl00_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl00_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip00_dbase :
    computeStripDBaseHi supTailN15To19Strip00.rhoLo supTailN15To19Strip00.rhoHi supTailN15To19Strip00.R
      supTailN15To19Strip00.bRhoHiHi supTailN15To19Strip00.bRhoLoHi supTailN15To19Strip00.sRhoLo = some ⟨false, 3633277066103015847⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip00_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip00 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G0_head :
    checkSupportHGroupHeader ⟨647, 320⟩ supTailN15To19S00G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G0B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩ ⟨false, 3633277066103015847⟩
      ⟨49459, 100000⟩ ⟨149459, 200000⟩ supTailN15To19S00G0B0 =
      some (⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩, ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩, ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩, ⟨⟨false, 362493218393875843⟩, ⟨false, 362493218393875843⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c
      ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 362493218393875843⟩, ⟨false, 362493218393875843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 51158710038584069⟩, ⟨false, 149588643683685810⟩), (⟨false, 50948035951908299⟩, ⟨false, 145534636894684073⟩), (⟨false, 50679963972494660⟩, ⟨false, 141773542971521824⟩), (⟨false, 50374638999652609⟩, ⟨false, 138275108378781382⟩), (⟨false, 50047945207072077⟩, ⟨false, 135015895192434387⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c
      ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨6369, 8192⟩, [⟨false, 10745940870736161⟩, ⟨false, 8903626333837174⟩, ⟨false, 7416140474121579⟩, ⟨false, 6209640707259763⟩, ⟨false, 5226488321478078⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c
      ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S00G0B0.highPanels =
      [some ⟨⟨6369, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12448191972830037⟩, ⟨false, 11896317527698958⟩, ⟨false, 11383220466595010⟩, ⟨false, 10905674957316844⟩, ⟨false, 10460748365926660⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨49459, 100000⟩ ⟨149459, 200000⟩ supTailN15To19S00G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 51158710038584069⟩, ⟨false, 149588643683685810⟩), (⟨false, 50948035951908299⟩, ⟨false, 145534636894684073⟩), (⟨false, 50679963972494660⟩, ⟨false, 141773542971521824⟩), (⟨false, 50374638999652609⟩, ⟨false, 138275108378781382⟩), (⟨false, 50047945207072077⟩, ⟨false, 135015895192434387⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨6369, 8192⟩, [⟨false, 10745940870736161⟩, ⟨false, 8903626333837174⟩, ⟨false, 7416140474121579⟩, ⟨false, 6209640707259763⟩, ⟨false, 5226488321478078⟩]⟩,
      some ⟨⟨6369, 8192⟩, ⟨1023, 1024⟩, [⟨false, 12448191972830037⟩, ⟨false, 11896317527698958⟩, ⟨false, 11383220466595010⟩, ⟨false, 10905674957316844⟩, ⟨false, 10460748365926660⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ ⟨49459, 100000⟩ ⟨149459, 200000⟩ supTailN15To19S00G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S00G0B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 362493218393875843⟩, ⟨false, 362493218393875843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S00G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 362493218393875843⟩, ⟨false, 362493218393875843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S00G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S00G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G0B0.c ⟨⟨false, 3192635642912142441⟩, ⟨false, 3192635642912142441⟩⟩ ⟨⟨false, 9703775968664443964⟩, ⟨false, 9703775968664443964⟩⟩ ⟨⟨false, 113972488895814981⟩, ⟨false, 113972488895814981⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S00G0B0.highPanels))) = []))))))
    supTailN15To19S00G0B0_fin

private theorem supTailN15To19S00G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ supTailN15To19S00G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S00G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S00G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S00G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S00G1_head :
    checkSupportHGroupHeader ⟨647, 320⟩ supTailN15To19S00G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G1B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩ ⟨false, 3633277066103015847⟩
      ⟨149459, 200000⟩ ⟨349459, 400000⟩ supTailN15To19S00G1B0 =
      some (⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩, ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩, ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩, ⟨⟨false, 360999705990393527⟩, ⟨false, 360999705990393527⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c
      ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 360999705990393527⟩, ⟨false, 360999705990393527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 46551412180779134⟩, ⟨false, 155750998706440777⟩), (⟨false, 46125396294565865⟩, ⟨false, 151559345399982600⟩), (⟨false, 45637257634622628⟩, ⟨false, 147666917409842403⟩), (⟨false, 45106863683118650⟩, ⟨false, 144043250539431337⟩), (⟨false, 44550015261162031⟩, ⟨false, 140662067328116329⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c
      ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G1B0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1683, 2048⟩, [⟨false, 15450368491177055⟩, ⟨false, 13121265368439596⟩, ⟨false, 11204275363641772⟩, ⟨false, 9619244231227560⟩, ⟨false, 8302490540773187⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c
      ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S00G1B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10700513035023984⟩, ⟨false, 10364308956681755⟩, ⟨false, 10044162944445364⟩, ⟨false, 9739194314390898⟩, ⟨false, 9448573916923948⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨149459, 200000⟩ ⟨349459, 400000⟩ supTailN15To19S00G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3, 10⟩, [(⟨false, 46551412180779134⟩, ⟨false, 155750998706440777⟩), (⟨false, 46125396294565865⟩, ⟨false, 151559345399982600⟩), (⟨false, 45637257634622628⟩, ⟨false, 147666917409842403⟩), (⟨false, 45106863683118650⟩, ⟨false, 144043250539431337⟩), (⟨false, 44550015261162031⟩, ⟨false, 140662067328116329⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1683, 2048⟩, [⟨false, 15450368491177055⟩, ⟨false, 13121265368439596⟩, ⟨false, 11204275363641772⟩, ⟨false, 9619244231227560⟩, ⟨false, 8302490540773187⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10700513035023984⟩, ⟨false, 10364308956681755⟩, ⟨false, 10044162944445364⟩, ⟨false, 9739194314390898⟩, ⟨false, 9448573916923948⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ ⟨149459, 200000⟩ ⟨349459, 400000⟩ supTailN15To19S00G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S00G1B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 360999705990393527⟩, ⟨false, 360999705990393527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S00G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 360999705990393527⟩, ⟨false, 360999705990393527⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S00G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S00G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G1B0.c ⟨⟨false, 3338310157322979074⟩, ⟨false, 3338310157322979074⟩⟩ ⟨⟨false, 10584980106807617496⟩, ⟨false, 10584980106807617496⟩⟩ ⟨⟨false, 113035264937304404⟩, ⟨false, 113035264937304404⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S00G1B0.highPanels))) = []))))))
    supTailN15To19S00G1B0_fin

private theorem supTailN15To19S00G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ supTailN15To19S00G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S00G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S00G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S00G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S00G2_head :
    checkSupportHGroupHeader ⟨647, 320⟩ supTailN15To19S00G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G2B0_bds :
    computeSubcellBounds ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩ ⟨false, 3633277066103015847⟩
      ⟨349459, 400000⟩ ⟨1, 1⟩ supTailN15To19S00G2B0 =
      some (⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩, ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩, ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩, ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G2B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c
      ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 37892083128356099⟩, ⟨false, 157131755928941144⟩), (⟨false, 37792572395029177⟩, ⟨false, 153154758784637079⟩), (⟨false, 37611805927132284⟩, ⟨false, 149431729938925530⟩), (⟨false, 37367316676211324⟩, ⟨false, 145940330807174552⟩), (⟨false, 37074008657767847⟩, ⟨false, 142660531908008985⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G2B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c
      ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S00G2B0.lowPanels =
      [some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 5307749141370246⟩, ⟨false, 1961005051271419⟩), (⟨false, 4824072540773604⟩, ⟨false, 1634642139600072⟩), (⟨false, 4371691544735041⟩, ⟨false, 1363299701713746⟩), (⟨false, 3952200816463534⟩, ⟨false, 1137609727214854⟩), (⟨false, 3565932890186822⟩, ⟨false, 949810774028835⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G2B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c
      ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S00G2B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1685, 2048⟩, [⟨false, 15442755906429461⟩, ⟨false, 13076911192403318⟩, ⟨false, 11127292736252266⟩, ⟨false, 9514231153705266⟩, ⟨false, 8174091853558731⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G2B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c
      ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S00G2B0.highPanels =
      [some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10689318003814445⟩, ⟨false, 10356780484935886⟩, ⟨false, 10039671583200486⟩, ⟨false, 9737170514364682⟩, ⟨false, 9448503047721756⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S00G2B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨349459, 400000⟩ ⟨1, 1⟩ supTailN15To19S00G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨3497, 12800⟩, [(⟨false, 37892083128356099⟩, ⟨false, 157131755928941144⟩), (⟨false, 37792572395029177⟩, ⟨false, 153154758784637079⟩), (⟨false, 37611805927132284⟩, ⟨false, 149431729938925530⟩), (⟨false, 37367316676211324⟩, ⟨false, 145940330807174552⟩), (⟨false, 37074008657767847⟩, ⟨false, 142660531908008985⟩)]⟩,
      some ⟨⟨3497, 12800⟩, ⟨31, 100⟩, [(⟨false, 5307749141370246⟩, ⟨false, 1961005051271419⟩), (⟨false, 4824072540773604⟩, ⟨false, 1634642139600072⟩), (⟨false, 4371691544735041⟩, ⟨false, 1363299701713746⟩), (⟨false, 3952200816463534⟩, ⟨false, 1137609727214854⟩), (⟨false, 3565932890186822⟩, ⟨false, 949810774028835⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1685, 2048⟩, [⟨false, 15442755906429461⟩, ⟨false, 13076911192403318⟩, ⟨false, 11127292736252266⟩, ⟨false, 9514231153705266⟩, ⟨false, 8174091853558731⟩]⟩,
      some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10689318003814445⟩, ⟨false, 10356780484935886⟩, ⟨false, 10039671583200486⟩, ⟨false, 9737170514364682⟩, ⟨false, 9448503047721756⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S00G2B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ ⟨349459, 400000⟩ ⟨1, 1⟩ supTailN15To19S00G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S00G2B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S00G2B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S00G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S00G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 350369209623422042⟩, ⟨false, 350369209623422042⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S00G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S00G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G2B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S00G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S00G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ supTailN15To19S00G2B0.c ⟨⟨false, 3409424199981992265⟩, ⟨false, 3409424199981992265⟩⟩ ⟨⟨false, 10671413645804589093⟩, ⟨false, 10671413645804589093⟩⟩ ⟨⟨false, 106476097949099194⟩, ⟨false, 106476097949099194⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S00G2B0.highPanels))) = []))))))
    supTailN15To19S00G2B0_fin

private theorem supTailN15To19S00G2_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨19, 10⟩ ⟨647, 320⟩ ⟨1047, 160⟩ ⟨363725507, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3633277066103015847⟩ supTailN15To19S00G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S00G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S00G2B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S00G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip00_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip00 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip00_head supTailN15To19Strip00_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S00G0, supTailN15To19S00G1, supTailN15To19S00G2] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S00G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S00G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN15To19S00G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN15To19Strip01_dbase :
    computeStripDBaseHi supTailN15To19Strip01.rhoLo supTailN15To19Strip01.rhoHi supTailN15To19Strip01.R
      supTailN15To19Strip01.bRhoHiHi supTailN15To19Strip01.bRhoLoHi supTailN15To19Strip01.sRhoLo = some ⟨false, 3775722141254263897⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip01_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip01 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G0_head :
    checkSupportHGroupHeader ⟨343, 160⟩ supTailN15To19S01G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G0B0_bds :
    computeSubcellBounds ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩ ⟨false, 3775722141254263897⟩
      ⟨46647, 100000⟩ ⟨146647, 200000⟩ supTailN15To19S01G0B0 =
      some (⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩, ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩, ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩, ⟨⟨false, 389174158688311012⟩, ⟨false, 389174158688311012⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c
      ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 389174158688311012⟩, ⟨false, 389174158688311012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 53642375313223484⟩, ⟨false, 153896563535598096⟩), (⟨false, 53525709223786844⟩, ⟨false, 149797157807656181⟩), (⟨false, 53330740096256528⟩, ⟨false, 145985285668491066⟩), (⟨false, 53079589304460492⟩, ⟨false, 142432400387480252⟩), (⟨false, 52790125733338855⟩, ⟨false, 139113333948844601⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c
      ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G0B0.highPanels =
      [some ⟨⟨29, 100⟩, ⟨6349, 8192⟩, [⟨false, 14125847790337863⟩, ⟨false, 11829630908751798⟩, ⟨false, 9950203511940761⟩, ⟨false, 8406376184041240⟩, ⟨false, 7133561830593320⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c
      ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S01G0B0.highPanels =
      [some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 13695808687771359⟩, ⟨false, 13131436834110299⟩, ⟨false, 12603998944658852⟩, ⟨false, 12110654302522318⟩, ⟨false, 11648800063848701⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨46647, 100000⟩ ⟨146647, 200000⟩ supTailN15To19S01G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨29, 100⟩, [(⟨false, 53642375313223484⟩, ⟨false, 153896563535598096⟩), (⟨false, 53525709223786844⟩, ⟨false, 149797157807656181⟩), (⟨false, 53330740096256528⟩, ⟨false, 145985285668491066⟩), (⟨false, 53079589304460492⟩, ⟨false, 142432400387480252⟩), (⟨false, 52790125733338855⟩, ⟨false, 139113333948844601⟩)]⟩]
      [some ⟨⟨29, 100⟩, ⟨6349, 8192⟩, [⟨false, 14125847790337863⟩, ⟨false, 11829630908751798⟩, ⟨false, 9950203511940761⟩, ⟨false, 8406376184041240⟩, ⟨false, 7133561830593320⟩]⟩,
      some ⟨⟨6349, 8192⟩, ⟨1023, 1024⟩, [⟨false, 13695808687771359⟩, ⟨false, 13131436834110299⟩, ⟨false, 12603998944658852⟩, ⟨false, 12110654302522318⟩, ⟨false, 11648800063848701⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ ⟨46647, 100000⟩ ⟨146647, 200000⟩ supTailN15To19S01G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S01G0B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 389174158688311012⟩, ⟨false, 389174158688311012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S01G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 389174158688311012⟩, ⟨false, 389174158688311012⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S01G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S01G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G0B0.c ⟨⟨false, 3316937874931329648⟩, ⟨false, 3316937874931329648⟩⟩ ⟨⟨false, 11066891774590640684⟩, ⟨false, 11066891774590640684⟩⟩ ⟨⟨false, 131367595439554446⟩, ⟨false, 131367595439554446⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S01G0B0.highPanels))) = []))))))
    supTailN15To19S01G0B0_fin

private theorem supTailN15To19S01G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ supTailN15To19S01G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S01G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S01G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S01G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S01G1_head :
    checkSupportHGroupHeader ⟨343, 160⟩ supTailN15To19S01G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G1B0_bds :
    computeSubcellBounds ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩ ⟨false, 3775722141254263897⟩
      ⟨146647, 200000⟩ ⟨346647, 400000⟩ supTailN15To19S01G1B0 =
      some (⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩, ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩, ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩, ⟨⟨false, 387084822197600000⟩, ⟨false, 387084822197600000⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c
      ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 387084822197600000⟩, ⟨false, 387084822197600000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 51929599339059717⟩, ⟨false, 160869048694421404⟩), (⟨false, 51499102218925499⟩, ⟨false, 156558857353552597⟩), (⟨false, 50990098124902580⟩, ⟨false, 152555210169027784⟩), (⟨false, 50425478142446224⟩, ⟨false, 148827022129986742⟩), (⟨false, 49823654993786831⟩, ⟨false, 145346983681800356⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c
      ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G1B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1681, 2048⟩, [⟨false, 18194907879522931⟩, ⟨false, 15535511647615138⟩, ⟨false, 13324651995017594⟩, ⟨false, 11480165622044209⟩, ⟨false, 9935685293099926⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c
      ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S01G1B0.highPanels =
      [some ⟨⟨1681, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11344513436163011⟩, ⟨false, 11014380442182568⟩, ⟨false, 10699588619558559⟩, ⟨false, 10398599540221103⟩, ⟨false, 10110719897801302⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨146647, 200000⟩ ⟨346647, 400000⟩ supTailN15To19S01G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 51929599339059717⟩, ⟨false, 160869048694421404⟩), (⟨false, 51499102218925499⟩, ⟨false, 156558857353552597⟩), (⟨false, 50990098124902580⟩, ⟨false, 152555210169027784⟩), (⟨false, 50425478142446224⟩, ⟨false, 148827022129986742⟩), (⟨false, 49823654993786831⟩, ⟨false, 145346983681800356⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1681, 2048⟩, [⟨false, 18194907879522931⟩, ⟨false, 15535511647615138⟩, ⟨false, 13324651995017594⟩, ⟨false, 11480165622044209⟩, ⟨false, 9935685293099926⟩]⟩,
      some ⟨⟨1681, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11344513436163011⟩, ⟨false, 11014380442182568⟩, ⟨false, 10699588619558559⟩, ⟨false, 10398599540221103⟩, ⟨false, 10110719897801302⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ ⟨146647, 200000⟩ ⟨346647, 400000⟩ supTailN15To19S01G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S01G1B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 387084822197600000⟩, ⟨false, 387084822197600000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S01G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 387084822197600000⟩, ⟨false, 387084822197600000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S01G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S01G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G1B0.c ⟨⟨false, 3467295933437637224⟩, ⟨false, 3467295933437637224⟩⟩ ⟨⟨false, 12014935234730143986⟩, ⟨false, 12014935234730143986⟩⟩ ⟨⟨false, 129960850740521235⟩, ⟨false, 129960850740521235⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S01G1B0.highPanels))) = []))))))
    supTailN15To19S01G1B0_fin

private theorem supTailN15To19S01G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ supTailN15To19S01G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S01G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S01G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S01G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S01G2_head :
    checkSupportHGroupHeader ⟨343, 160⟩ supTailN15To19S01G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G2B0_bds :
    computeSubcellBounds ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩ ⟨false, 3775722141254263897⟩
      ⟨346647, 400000⟩ ⟨1, 1⟩ supTailN15To19S01G2B0 =
      some (⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩, ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩, ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩, ⟨⟨false, 376769922824042306⟩, ⟨false, 376769922824042306⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G2B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c
      ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 376769922824042306⟩, ⟨false, 376769922824042306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 47531038552141075⟩, ⟨false, 164108962477101009⟩), (⟨false, 47130329763191798⟩, ⟨false, 159766410674496730⟩), (⟨false, 46650015304628448⟩, ⟨false, 155726242924191347⟩), (⟨false, 46111455054210401⟩, ⟨false, 151958685589504131⟩), (⟨false, 45531980940559657⟩, ⟨false, 148437461196001431⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G2B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c
      ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S01G2B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨1685, 2048⟩, [⟨false, 19779376152104491⟩, ⟨false, 16911232403784939⟩, ⟨false, 14516261675885817⟩, ⟨false, 12510225976072769⟩, ⟨false, 10824575300442201⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G2B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c
      ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S01G2B0.highPanels =
      [some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11148157568962115⟩, ⟨false, 10821607833542950⟩, ⟨false, 10511971325369215⟩, ⟨false, 10215565778783149⟩, ⟨false, 9931743934109435⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S01G2B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨346647, 400000⟩ ⟨1, 1⟩ supTailN15To19S01G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 47531038552141075⟩, ⟨false, 164108962477101009⟩), (⟨false, 47130329763191798⟩, ⟨false, 159766410674496730⟩), (⟨false, 46650015304628448⟩, ⟨false, 155726242924191347⟩), (⟨false, 46111455054210401⟩, ⟨false, 151958685589504131⟩), (⟨false, 45531980940559657⟩, ⟨false, 148437461196001431⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨1685, 2048⟩, [⟨false, 19779376152104491⟩, ⟨false, 16911232403784939⟩, ⟨false, 14516261675885817⟩, ⟨false, 12510225976072769⟩, ⟨false, 10824575300442201⟩]⟩,
      some ⟨⟨1685, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11148157568962115⟩, ⟨false, 10821607833542950⟩, ⟨false, 10511971325369215⟩, ⟨false, 10215565778783149⟩, ⟨false, 9931743934109435⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S01G2B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ ⟨346647, 400000⟩ ⟨1, 1⟩ supTailN15To19S01G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S01G2B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 376769922824042306⟩, ⟨false, 376769922824042306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S01G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 376769922824042306⟩, ⟨false, 376769922824042306⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S01G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S01G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G2B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S01G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S01G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ supTailN15To19S01G2B0.c ⟨⟨false, 3539020585908517438⟩, ⟨false, 3539020585908517438⟩⟩ ⟨⟨false, 12126503131303863601⟩, ⟨false, 12126503131303863601⟩⟩ ⟨⟨false, 123126834027822633⟩, ⟨false, 123126834027822633⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S01G2B0.highPanels))) = []))))))
    supTailN15To19S01G2B0_fin

private theorem supTailN15To19S01G2_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨647, 320⟩ ⟨343, 160⟩ ⟨543, 80⟩ ⟨70264353, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3775722141254263897⟩ supTailN15To19S01G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S01G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S01G2B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S01G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip01_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip01 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip01_head supTailN15To19Strip01_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S01G0, supTailN15To19S01G1, supTailN15To19S01G2] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S01G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S01G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN15To19S01G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN15To19Strip02_dbase :
    computeStripDBaseHi supTailN15To19Strip02.rhoLo supTailN15To19Strip02.rhoHi supTailN15To19Strip02.R
      supTailN15To19Strip02.bRhoHiHi supTailN15To19Strip02.bRhoLoHi supTailN15To19Strip02.sRhoLo = some ⟨false, 3919250988343064666⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip02_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip02 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S02G0_head :
    checkSupportHGroupHeader ⟨145, 64⟩ supTailN15To19S02G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S02G0B0_bds :
    computeSubcellBounds ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ ⟨679165469, 1000000000⟩ ⟨false, 3919250988343064666⟩
      ⟨44137, 100000⟩ ⟨1, 1⟩ supTailN15To19S02G0B0 =
      some (⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩, ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩, ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩, ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c
      ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S02G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6157, 51200⟩, [(⟨false, 6587462661006063⟩, ⟨false, 114747339290732068⟩), (⟨false, 6923790623579271⟩, ⟨false, 113875653617798667⟩), (⟨false, 7249213177820853⟩, ⟨false, 113016750367738916⟩), (⟨false, 7564034433591521⟩, ⟨false, 112170358381007683⟩), (⟨false, 7868552030126119⟩, ⟨false, 111336244262681124⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c
      ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S02G0B0.lowPanels =
      [some ⟨⟨6157, 51200⟩, ⟨13949, 51200⟩, [(⟨false, 32192857814632244⟩, ⟨false, 54493590669348191⟩), (⟨false, 31997191296599168⟩, ⟨false, 51407681423968614⟩), (⟨false, 31700716893417261⟩, ⟨false, 48531753645159425⟩), (⟨false, 31320292588197753⟩, ⟨false, 45849168921138478⟩), (⟨false, 30870608815757900⟩, ⟨false, 43344761997128574⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_low2 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c
      ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 supTailN15To19S02G0B0.lowPanels =
      [some ⟨⟨13949, 51200⟩, ⟨8, 25⟩, [(⟨false, 8920399915069127⟩, ⟨false, 3862866641190127⟩), (⟨false, 8268038681997502⟩, ⟨false, 3307704181750241⟩), (⟨false, 7633904991791479⟩, ⟨false, 2832930817413197⟩), (⟨false, 7024484501147988⟩, ⟨false, 2426818326400556⟩), (⟨false, 6444255184047854⟩, ⟨false, 2079362267256022⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c
      ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S02G0B0.highPanels =
      [some ⟨⟨8, 25⟩, ⟨31, 50⟩, [⟨false, 14533822973521810⟩, ⟨false, 12157119161730098⟩, ⟨false, 10176909523355227⟩, ⟨false, 8525870279796558⟩, ⟨false, 7148289103172852⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c
      ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S02G0B0.highPanels =
      [some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 21642291771189775⟩, ⟨false, 20230600409552045⟩, ⟨false, 18961798777619684⟩, ⟨false, 17818377561579953⟩, ⟨false, 16785012695052210⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S02G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ ⟨679165469, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨44137, 100000⟩ ⟨1, 1⟩ supTailN15To19S02G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6157, 51200⟩, [(⟨false, 6587462661006063⟩, ⟨false, 114747339290732068⟩), (⟨false, 6923790623579271⟩, ⟨false, 113875653617798667⟩), (⟨false, 7249213177820853⟩, ⟨false, 113016750367738916⟩), (⟨false, 7564034433591521⟩, ⟨false, 112170358381007683⟩), (⟨false, 7868552030126119⟩, ⟨false, 111336244262681124⟩)]⟩,
      some ⟨⟨6157, 51200⟩, ⟨13949, 51200⟩, [(⟨false, 32192857814632244⟩, ⟨false, 54493590669348191⟩), (⟨false, 31997191296599168⟩, ⟨false, 51407681423968614⟩), (⟨false, 31700716893417261⟩, ⟨false, 48531753645159425⟩), (⟨false, 31320292588197753⟩, ⟨false, 45849168921138478⟩), (⟨false, 30870608815757900⟩, ⟨false, 43344761997128574⟩)]⟩,
      some ⟨⟨13949, 51200⟩, ⟨8, 25⟩, [(⟨false, 8920399915069127⟩, ⟨false, 3862866641190127⟩), (⟨false, 8268038681997502⟩, ⟨false, 3307704181750241⟩), (⟨false, 7633904991791479⟩, ⟨false, 2832930817413197⟩), (⟨false, 7024484501147988⟩, ⟨false, 2426818326400556⟩), (⟨false, 6444255184047854⟩, ⟨false, 2079362267256022⟩)]⟩]
      [some ⟨⟨8, 25⟩, ⟨31, 50⟩, [⟨false, 14533822973521810⟩, ⟨false, 12157119161730098⟩, ⟨false, 10176909523355227⟩, ⟨false, 8525870279796558⟩, ⟨false, 7148289103172852⟩]⟩,
      some ⟨⟨31, 50⟩, ⟨1023, 1024⟩, [⟨false, 21642291771189775⟩, ⟨false, 20230600409552045⟩, ⟨false, 18961798777619684⟩, ⟨false, 17818377561579953⟩, ⟨false, 16785012695052210⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S02G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ ⟨679165469, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3919250988343064666⟩ ⟨44137, 100000⟩ ⟨1, 1⟩ supTailN15To19S02G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S02G0B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S02G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S02G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S02G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S02G0B0_low1 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 2 (supTailN15To19S02G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S02G0B0_low2 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 415327021860970650⟩, ⟨false, 415327021860970650⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 3 (supTailN15To19S02G0B0.lowPanels))) = []))))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S02G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S02G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S02G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S02G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ supTailN15To19S02G0B0.c ⟨⟨false, 3765009288481734656⟩, ⟨false, 3765009288481734656⟩⟩ ⟨⟨false, 13649870879525781176⟩, ⟨false, 13649870879525781176⟩⟩ ⟨⟨false, 149616894470821347⟩, ⟨false, 149616894470821347⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S02G0B0.highPanels))) = []))))))
    supTailN15To19S02G0B0_fin

private theorem supTailN15To19S02G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨343, 160⟩ ⟨145, 64⟩ ⟨225, 32⟩ ⟨679165469, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 3919250988343064666⟩ supTailN15To19S02G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S02G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S02G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S02G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip02_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip02 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip02_head supTailN15To19Strip02_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S02G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S02G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN15To19Strip03_dbase :
    computeStripDBaseHi supTailN15To19Strip03.rhoLo supTailN15To19Strip03.rhoHi supTailN15To19Strip03.R
      supTailN15To19Strip03.bRhoHiHi supTailN15To19Strip03.bRhoLoHi supTailN15To19Strip03.sRhoLo = some ⟨false, 4063754913703477237⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip03_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip03 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S03G0_head :
    checkSupportHGroupHeader ⟨191, 80⟩ supTailN15To19S03G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S03G0B0_bds :
    computeSubcellBounds ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ ⟨131387221, 200000000⟩ ⟨false, 4063754913703477237⟩
      ⟨10471, 25000⟩ ⟨1, 1⟩ supTailN15To19S03G0B0 =
      some (⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩, ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩, ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩, ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S03G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c
      ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S03G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 25011539895991640⟩, ⟨false, 161353572945141656⟩), (⟨false, 25690483077489902⟩, ⟨false, 158596197449617838⟩), (⟨false, 26294582436057130⟩, ⟨false, 155941138617808147⟩), (⟨false, 26829841577202076⟩, ⟨false, 153383285081482628⟩), (⟨false, 27301742244407261⟩, ⟨false, 150918071445822807⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S03G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c
      ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S03G0B0.lowPanels =
      [some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 26630565629945373⟩, ⟨false, 18038030536622742⟩), (⟨false, 25500135922772784⟩, ⟨false, 16163532785753829⟩), (⟨false, 24338020417816641⟩, ⟨false, 14494831364169184⟩), (⟨false, 23163768499981011⟩, ⟨false, 13008072119045976⟩), (⟨false, 21993046054165492⟩, ⟨false, 11682309644714680⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S03G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c
      ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S03G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨3015, 4096⟩, [⟨false, 22376315979150154⟩, ⟨false, 19101272948844306⟩, ⟨false, 16322048448822435⟩, ⟨false, 13961851975404777⟩, ⟨false, 11955991884460287⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S03G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c
      ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S03G0B0.highPanels =
      [some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18188168946327431⟩, ⟨false, 17371884001532296⟩, ⟨false, 16608391504958828⟩, ⟨false, 15893692171219275⟩, ⟨false, 15224115565506781⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S03G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ ⟨131387221, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10471, 25000⟩ ⟨1, 1⟩ supTailN15To19S03G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 25011539895991640⟩, ⟨false, 161353572945141656⟩), (⟨false, 25690483077489902⟩, ⟨false, 158596197449617838⟩), (⟨false, 26294582436057130⟩, ⟨false, 155941138617808147⟩), (⟨false, 26829841577202076⟩, ⟨false, 153383285081482628⟩), (⟨false, 27301742244407261⟩, ⟨false, 150918071445822807⟩)]⟩,
      some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 26630565629945373⟩, ⟨false, 18038030536622742⟩), (⟨false, 25500135922772784⟩, ⟨false, 16163532785753829⟩), (⟨false, 24338020417816641⟩, ⟨false, 14494831364169184⟩), (⟨false, 23163768499981011⟩, ⟨false, 13008072119045976⟩), (⟨false, 21993046054165492⟩, ⟨false, 11682309644714680⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨3015, 4096⟩, [⟨false, 22376315979150154⟩, ⟨false, 19101272948844306⟩, ⟨false, 16322048448822435⟩, ⟨false, 13961851975404777⟩, ⟨false, 11955991884460287⟩]⟩,
      some ⟨⟨3015, 4096⟩, ⟨1023, 1024⟩, [⟨false, 18188168946327431⟩, ⟨false, 17371884001532296⟩, ⟨false, 16608391504958828⟩, ⟨false, 15893692171219275⟩, ⟨false, 15224115565506781⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S03G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ ⟨131387221, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4063754913703477237⟩ ⟨10471, 25000⟩ ⟨1, 1⟩ supTailN15To19S03G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S03G0B0_bds supTailN15To19Sl00_a0_eq supTailN15To19Sl00_endN_eq supTailN15To19Sl00_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S03G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S03G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S03G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S03G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 441058037458194825⟩, ⟨false, 441058037458194825⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S03G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S03G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S03G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S03G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S03G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ supTailN15To19S03G0B0.c ⟨⟨false, 3905521596855694132⟩, ⟨false, 3905521596855694132⟩⟩ ⟨⟨false, 15241537721700511136⟩, ⟨false, 15241537721700511136⟩⟩ ⟨⟨false, 168729780500374145⟩, ⟨false, 168729780500374145⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S03G0B0.highPanels))) = []))))))
    supTailN15To19S03G0B0_fin

private theorem supTailN15To19S03G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨145, 64⟩ ⟨191, 80⟩ ⟨291, 40⟩ ⟨131387221, 200000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4063754913703477237⟩ supTailN15To19S03G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S03G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S03G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S03G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip03_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip03 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip03_head supTailN15To19Strip03_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S03G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S03G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
