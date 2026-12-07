module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN15To19Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN15To19Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip06_dbase :
    computeStripDBaseHi supTailN15To19Strip06.rhoLo supTailN15To19Strip06.rhoHi supTailN15To19Strip06.R
      supTailN15To19Strip06.bRhoHiHi supTailN15To19Strip06.bRhoLoHi supTailN15To19Strip06.sRhoLo = some ⟨false, 4993328536273825612⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip06_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip06 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G0_head :
    checkSupportHGroupHeader ⟨499, 160⟩ supTailN15To19S06G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G0B0_bds :
    computeSubcellBounds ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩ ⟨false, 4993328536273825612⟩
      ⟨1002, 3125⟩ ⟨4127, 6250⟩ supTailN15To19S06G0B0 =
      some (⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩, ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩, ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩, ⟨⟨false, 590031439970720367⟩, ⟨false, 590031439970720367⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c
      ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 590031439970720367⟩, ⟨false, 590031439970720367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 77255575027786823⟩, ⟨false, 197348489134959044⟩), (⟨false, 77923377691466171⟩, ⟨false, 192605839423624078⟩), (⟨false, 78397042904682687⟩, ⟨false, 188150865559979775⟩), (⟨false, 78707628964076523⟩, ⟨false, 183959837986575711⟩), (⟨false, 78882058114236178⟩, ⟨false, 180011142917002145⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c
      ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G0B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨1693, 2048⟩, [⟨false, 45721384260403417⟩, ⟨false, 40827052396722046⟩, ⟨false, 36494162619115935⟩, ⟨false, 32655498695244389⟩, ⟨false, 29252120679061468⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c
      ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S06G0B0.highPanels =
      [some ⟨⟨1693, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12091965154996943⟩, ⟨false, 11813861790794521⟩, ⟨false, 11544055976453734⟩, ⟨false, 11284074782440540⟩, ⟨false, 11031857357206943⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1002, 3125⟩ ⟨4127, 6250⟩ supTailN15To19S06G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 77255575027786823⟩, ⟨false, 197348489134959044⟩), (⟨false, 77923377691466171⟩, ⟨false, 192605839423624078⟩), (⟨false, 78397042904682687⟩, ⟨false, 188150865559979775⟩), (⟨false, 78707628964076523⟩, ⟨false, 183959837986575711⟩), (⟨false, 78882058114236178⟩, ⟨false, 180011142917002145⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨1693, 2048⟩, [⟨false, 45721384260403417⟩, ⟨false, 40827052396722046⟩, ⟨false, 36494162619115935⟩, ⟨false, 32655498695244389⟩, ⟨false, 29252120679061468⟩]⟩,
      some ⟨⟨1693, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12091965154996943⟩, ⟨false, 11813861790794521⟩, ⟨false, 11544055976453734⟩, ⟨false, 11284074782440540⟩, ⟨false, 11031857357206943⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ ⟨1002, 3125⟩ ⟨4127, 6250⟩ supTailN15To19S06G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S06G0B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 590031439970720367⟩, ⟨false, 590031439970720367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S06G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 590031439970720367⟩, ⟨false, 590031439970720367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S06G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S06G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G0B0.c ⟨⟨false, 4356971070414597203⟩, ⟨false, 4356971070414597203⟩⟩ ⟨⟨false, 24475166181096156609⟩, ⟨false, 24475166181096156609⟩⟩ ⟨⟨false, 301960800247748517⟩, ⟨false, 301960800247748517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S06G0B0.highPanels))) = []))))))
    supTailN15To19S06G0B0_fin

private theorem supTailN15To19S06G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ supTailN15To19S06G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S06G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S06G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S06G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S06G1_head :
    checkSupportHGroupHeader ⟨499, 160⟩ supTailN15To19S06G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G1B0_bds :
    computeSubcellBounds ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩ ⟨false, 4993328536273825612⟩
      ⟨4127, 6250⟩ ⟨10377, 12500⟩ supTailN15To19S06G1B0 =
      some (⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩, ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩, ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩, ⟨⟨false, 585692794516270813⟩, ⟨false, 585692794516270813⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c
      ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 585692794516270813⟩, ⟨false, 585692794516270813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 73043199893086357⟩, ⟨false, 202776683440437537⟩), (⟨false, 73467368692939306⟩, ⟨false, 197920700941556231⟩), (⟨false, 73694697887399937⟩, ⟨false, 193357855399065442⟩), (⟨false, 73756006098870165⟩, ⟨false, 189064030702366685⟩), (⟨false, 73678071083337765⟩, ⟨false, 185017360231049703⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c
      ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G1B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨7787, 9216⟩, [⟨false, 51543053957999185⟩, ⟨false, 46488758835948839⟩, ⟨false, 41975464343170042⟩, ⟨false, 37943171047713870⟩, ⟨false, 34337808223898088⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c
      ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S06G1B0.highPanels =
      [some ⟨⟨7787, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10552658002457541⟩, ⟨false, 10365437455341979⟩, ⟨false, 10182439237031843⟩, ⟨false, 10003557706097481⟩, ⟨false, 9828690007274710⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨4127, 6250⟩ ⟨10377, 12500⟩ supTailN15To19S06G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 73043199893086357⟩, ⟨false, 202776683440437537⟩), (⟨false, 73467368692939306⟩, ⟨false, 197920700941556231⟩), (⟨false, 73694697887399937⟩, ⟨false, 193357855399065442⟩), (⟨false, 73756006098870165⟩, ⟨false, 189064030702366685⟩), (⟨false, 73678071083337765⟩, ⟨false, 185017360231049703⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨7787, 9216⟩, [⟨false, 51543053957999185⟩, ⟨false, 46488758835948839⟩, ⟨false, 41975464343170042⟩, ⟨false, 37943171047713870⟩, ⟨false, 34337808223898088⟩]⟩,
      some ⟨⟨7787, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10552658002457541⟩, ⟨false, 10365437455341979⟩, ⟨false, 10182439237031843⟩, ⟨false, 10003557706097481⟩, ⟨false, 9828690007274710⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ ⟨4127, 6250⟩ ⟨10377, 12500⟩ supTailN15To19S06G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S06G1B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 585692794516270813⟩, ⟨false, 585692794516270813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S06G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 585692794516270813⟩, ⟨false, 585692794516270813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S06G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S06G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G1B0.c ⟨⟨false, 4508653249821803833⟩, ⟨false, 4508653249821803833⟩⟩ ⟨⟨false, 25926472698527468529⟩, ⟨false, 25926472698527468529⟩⟩ ⟨⟨false, 297536344128871062⟩, ⟨false, 297536344128871062⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S06G1B0.highPanels))) = []))))))
    supTailN15To19S06G1B0_fin

private theorem supTailN15To19S06G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ supTailN15To19S06G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S06G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S06G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S06G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S06G2_head :
    checkSupportHGroupHeader ⟨499, 160⟩ supTailN15To19S06G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G2B0_bds :
    computeSubcellBounds ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩ ⟨false, 4993328536273825612⟩
      ⟨10377, 12500⟩ ⟨1, 1⟩ supTailN15To19S06G2B0 =
      some (⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩, ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩, ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩, ⟨⟨false, 577658416401946366⟩, ⟨false, 577658416401946366⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G2B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c
      ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 577658416401946366⟩, ⟨false, 577658416401946366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 71022124784562094⟩, ⟨false, 208492121215956449⟩), (⟨false, 71403433664068421⟩, ⟨false, 203528107812381776⟩), (⟨false, 71588071169690804⟩, ⟨false, 198861999064932413⟩), (⟨false, 71606221259032284⟩, ⟨false, 194469397736426399⟩), (⟨false, 71484196382717149⟩, ⟨false, 190328340221072410⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G2B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c
      ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S06G2B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨7811, 9216⟩, [⟨false, 52406740600937204⟩, ⟨false, 47382285490855937⟩, ⟨false, 42878317300412487⟩, ⟨false, 38838505115089533⟩, ⟨false, 35213301259957998⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G2B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c
      ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S06G2B0.highPanels =
      [some ⟨⟨7811, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10002881571406443⟩, ⟨false, 9812610856653504⟩, ⟨false, 9626800594195651⟩, ⟨false, 9445335408200169⟩, ⟨false, 9268103066571661⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S06G2B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10377, 12500⟩ ⟨1, 1⟩ supTailN15To19S06G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 71022124784562094⟩, ⟨false, 208492121215956449⟩), (⟨false, 71403433664068421⟩, ⟨false, 203528107812381776⟩), (⟨false, 71588071169690804⟩, ⟨false, 198861999064932413⟩), (⟨false, 71606221259032284⟩, ⟨false, 194469397736426399⟩), (⟨false, 71484196382717149⟩, ⟨false, 190328340221072410⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨7811, 9216⟩, [⟨false, 52406740600937204⟩, ⟨false, 47382285490855937⟩, ⟨false, 42878317300412487⟩, ⟨false, 38838505115089533⟩, ⟨false, 35213301259957998⟩]⟩,
      some ⟨⟨7811, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10002881571406443⟩, ⟨false, 9812610856653504⟩, ⟨false, 9626800594195651⟩, ⟨false, 9445335408200169⟩, ⟨false, 9268103066571661⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S06G2B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ ⟨10377, 12500⟩ ⟨1, 1⟩ supTailN15To19S06G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S06G2B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 577658416401946366⟩, ⟨false, 577658416401946366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S06G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 577658416401946366⟩, ⟨false, 577658416401946366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S06G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S06G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G2B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S06G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S06G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ supTailN15To19S06G2B0.c ⟨⟨false, 4606632626494405517⟩, ⟨false, 4606632626494405517⟩⟩ ⟨⟨false, 26226709261018056160⟩, ⟨false, 26226709261018056160⟩⟩ ⟨⟨false, 289429284393298272⟩, ⟨false, 289429284393298272⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S06G2B0.highPanels))) = []))))))
    supTailN15To19S06G2B0_fin

private theorem supTailN15To19S06G2_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨23, 8⟩ ⟨499, 160⟩ ⟨699, 80⟩ ⟨545773543, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4993328536273825612⟩ supTailN15To19S06G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S06G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S06G2B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S06G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip06_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip06 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip06_head supTailN15To19Strip06_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S06G0, supTailN15To19S06G1, supTailN15To19S06G2] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S06G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S06G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN15To19S06G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN15To19Strip07_dbase :
    computeStripDBaseHi supTailN15To19Strip07.rhoLo supTailN15To19Strip07.rhoHi supTailN15To19Strip07.R
      supTailN15To19Strip07.bRhoHiHi supTailN15To19Strip07.bRhoLoHi supTailN15To19Strip07.sRhoLo = some ⟨false, 5291645376294766015⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip07_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip07 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S07G0_head :
    checkSupportHGroupHeader ⟨269, 80⟩ supTailN15To19S07G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S07G0B0_bds :
    computeSubcellBounds ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ ⟨51570279, 100000000⟩ ⟨false, 5291645376294766015⟩
      ⟨29739, 100000⟩ ⟨1, 1⟩ supTailN15To19S07G0B0 =
      some (⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩, ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩, ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩, ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S07G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c
      ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S07G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6813, 25600⟩, [(⟨false, 35100540446735096⟩, ⟨false, 203967873935547579⟩), (⟨false, 36219497694143390⟩, ⟨false, 200796422106588199⟩), (⟨false, 37238420028557558⟩, ⟨false, 197731291657564862⟩), (⟨false, 38164122783554608⟩, ⟨false, 194767933996288928⟩), (⟨false, 39003070850681776⟩, ⟨false, 191902031614444763⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S07G0B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c
      ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S07G0B0.lowPanels =
      [some ⟨⟨6813, 25600⟩, ⟨19, 50⟩, [(⟨false, 36034388378093977⟩, ⟨false, 22411457635017300⟩), (⟨false, 35450179803329621⟩, ⟨false, 20422297467434008⟩), (⟨false, 34751501168388203⟩, ⟨false, 18616520160426902⟩), (⟨false, 33961517324106149⟩, ⟨false, 16976583988620740⟩), (⟨false, 33100457698986578⟩, ⟨false, 15486684119115538⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S07G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c
      ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S07G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨7859, 9216⟩, [⟨false, 62318263630416772⟩, ⟨false, 57144739399229356⟩, ⟨false, 52428793743732593⟩, ⟨false, 48128527494338314⟩, ⟨false, 44206550193491319⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S07G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c
      ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S07G0B0.highPanels =
      [some ⟨⟨7859, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9430540292147277⟩, ⟨false, 9256251266328219⟩, ⟨false, 9085766033086080⟩, ⟨false, 8918993998039280⟩, ⟨false, 8755846833074038⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S07G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ ⟨51570279, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨29739, 100000⟩ ⟨1, 1⟩ supTailN15To19S07G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6813, 25600⟩, [(⟨false, 35100540446735096⟩, ⟨false, 203967873935547579⟩), (⟨false, 36219497694143390⟩, ⟨false, 200796422106588199⟩), (⟨false, 37238420028557558⟩, ⟨false, 197731291657564862⟩), (⟨false, 38164122783554608⟩, ⟨false, 194767933996288928⟩), (⟨false, 39003070850681776⟩, ⟨false, 191902031614444763⟩)]⟩,
      some ⟨⟨6813, 25600⟩, ⟨19, 50⟩, [(⟨false, 36034388378093977⟩, ⟨false, 22411457635017300⟩), (⟨false, 35450179803329621⟩, ⟨false, 20422297467434008⟩), (⟨false, 34751501168388203⟩, ⟨false, 18616520160426902⟩), (⟨false, 33961517324106149⟩, ⟨false, 16976583988620740⟩), (⟨false, 33100457698986578⟩, ⟨false, 15486684119115538⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨7859, 9216⟩, [⟨false, 62318263630416772⟩, ⟨false, 57144739399229356⟩, ⟨false, 52428793743732593⟩, ⟨false, 48128527494338314⟩, ⟨false, 44206550193491319⟩]⟩,
      some ⟨⟨7859, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9430540292147277⟩, ⟨false, 9256251266328219⟩, ⟨false, 9085766033086080⟩, ⟨false, 8918993998039280⟩, ⟨false, 8755846833074038⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S07G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ ⟨51570279, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5291645376294766015⟩ ⟨29739, 100000⟩ ⟨1, 1⟩ supTailN15To19S07G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S07G0B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S07G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S07G0B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S07G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S07G0B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 638472229760752364⟩, ⟨false, 638472229760752364⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S07G0B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S07G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S07G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S07G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S07G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ supTailN15To19S07G0B0.c ⟨⟨false, 5029620063847369933⟩, ⟨false, 5029620063847369933⟩⟩ ⟨⟨false, 30435450391250545781⟩, ⟨false, 30435450391250545781⟩⟩ ⟨⟨false, 353577226677437084⟩, ⟨false, 353577226677437084⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S07G0B0.highPanels))) = []))))))
    supTailN15To19S07G0B0_fin

private theorem supTailN15To19S07G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨499, 160⟩ ⟨269, 80⟩ ⟨369, 40⟩ ⟨51570279, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5291645376294766015⟩ supTailN15To19S07G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S07G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S07G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S07G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip07_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip07 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip07_head supTailN15To19Strip07_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S07G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S07G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN15To19Strip08_dbase :
    computeStripDBaseHi supTailN15To19Strip08.rhoLo supTailN15To19Strip08.rhoHi supTailN15To19Strip08.R
      supTailN15To19Strip08.bRhoHiHi supTailN15To19Strip08.bRhoLoHi supTailN15To19Strip08.sRhoLo = some ⟨false, 5591752945860300936⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip08_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip08 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S08G0_head :
    checkSupportHGroupHeader ⟨577, 160⟩ supTailN15To19S08G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S08G0B0_bds :
    computeSubcellBounds ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ ⟨244218867, 500000000⟩ ⟨false, 5591752945860300936⟩
      ⟨27729, 100000⟩ ⟨1, 1⟩ supTailN15To19S08G0B0 =
      some (⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩, ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩, ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩, ⟨⟨false, 686568484034505967⟩, ⟨false, 686568484034505967⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S08G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c
      ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 686568484034505967⟩, ⟨false, 686568484034505967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 73234331252085598⟩, ⟨false, 231180064704148186⟩), (⟨false, 74347123903918043⟩, ⟨false, 226222083009892136⟩), (⟨false, 75235338199670317⟩, ⟨false, 221521464705795791⟩), (⟨false, 75924608155014760⟩, ⟨false, 217060357815270327⟩), (⟨false, 76437764460757822⟩, ⟨false, 212822335120008151⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S08G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c
      ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S08G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨7811, 9216⟩, [⟨false, 75955717769953127⟩, ⟨false, 70359674873084051⟩, ⟨false, 65204318781714084⟩, ⟨false, 60453664025981711⟩, ⟨false, 56074727260705644⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S08G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c
      ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S08G0B0.highPanels =
      [some ⟨⟨7811, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10812581871914576⟩, ⟨false, 10658720847202687⟩, ⟨false, 10507546330536486⟩, ⟨false, 10359006745848621⟩, ⟨false, 10213051557870736⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ ⟨244218867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨27729, 100000⟩ ⟨1, 1⟩ supTailN15To19S08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 73234331252085598⟩, ⟨false, 231180064704148186⟩), (⟨false, 74347123903918043⟩, ⟨false, 226222083009892136⟩), (⟨false, 75235338199670317⟩, ⟨false, 221521464705795791⟩), (⟨false, 75924608155014760⟩, ⟨false, 217060357815270327⟩), (⟨false, 76437764460757822⟩, ⟨false, 212822335120008151⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨7811, 9216⟩, [⟨false, 75955717769953127⟩, ⟨false, 70359674873084051⟩, ⟨false, 65204318781714084⟩, ⟨false, 60453664025981711⟩, ⟨false, 56074727260705644⟩]⟩,
      some ⟨⟨7811, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10812581871914576⟩, ⟨false, 10658720847202687⟩, ⟨false, 10507546330536486⟩, ⟨false, 10359006745848621⟩, ⟨false, 10213051557870736⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S08G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ ⟨244218867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5591752945860300936⟩ ⟨27729, 100000⟩ ⟨1, 1⟩ supTailN15To19S08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S08G0B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 686568484034505967⟩, ⟨false, 686568484034505967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S08G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 686568484034505967⟩, ⟨false, 686568484034505967⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S08G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S08G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ supTailN15To19S08G0B0.c ⟨⟨false, 5310644680595288884⟩, ⟨false, 5310644680595288884⟩⟩ ⟨⟨false, 34917817201432749925⟩, ⟨false, 34917817201432749925⟩⟩ ⟨⟨false, 408853752303095225⟩, ⟨false, 408853752303095225⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S08G0B0.highPanels))) = []))))))
    supTailN15To19S08G0B0_fin

private theorem supTailN15To19S08G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨269, 80⟩ ⟨577, 160⟩ ⟨777, 80⟩ ⟨244218867, 500000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5591752945860300936⟩ supTailN15To19S08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S08G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S08G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip08_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip08 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip08_head supTailN15To19Strip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S08G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S08G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN15To19Strip09_dbase :
    computeStripDBaseHi supTailN15To19Strip09.rhoLo supTailN15To19Strip09.rhoHi supTailN15To19Strip09.R
      supTailN15To19Strip09.bRhoHiHi supTailN15To19Strip09.bRhoLoHi supTailN15To19Strip09.sRhoLo = some ⟨false, 5893394064541435265⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip09_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip09 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S09G0_head :
    checkSupportHGroupHeader ⟨77, 20⟩ supTailN15To19S09G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S09G0B0_bds :
    computeSubcellBounds ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ ⟨463645013, 1000000000⟩ ⟨false, 5893394064541435265⟩
      ⟨12987, 50000⟩ ⟨1, 1⟩ supTailN15To19S09G0B0 =
      some (⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩, ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩, ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩, ⟨⟨false, 734407210201852403⟩, ⟨false, 734407210201852403⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S09G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c
      ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 734407210201852403⟩, ⟨false, 734407210201852403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 80051625225027482⟩, ⟨false, 241617139060736856⟩), (⟨false, 81722074983648709⟩, ⟨false, 236623840270072851⟩), (⟨false, 83161047096490304⟩, ⟨false, 231878521677535305⟩), (⟨false, 84394248659188689⟩, ⟨false, 227364821672551429⟩), (⟨false, 85446571070577438⟩, ⟨false, 223067616251035640⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S09G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c
      ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S09G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨2609, 3072⟩, [⟨false, 81793135736709733⟩, ⟨false, 76276815810279002⟩, ⟨false, 71154668686939626⟩, ⟨false, 66397579788645846⟩, ⟨false, 61978628786826937⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S09G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c
      ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S09G0B0.highPanels =
      [some ⟨⟨2609, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10653855834658296⟩, ⟨false, 10507403078341031⟩, ⟨false, 10363374659986409⟩, ⟨false, 10221726647756315⟩, ⟨false, 10082415945720153⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ ⟨463645013, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨12987, 50000⟩ ⟨1, 1⟩ supTailN15To19S09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 80051625225027482⟩, ⟨false, 241617139060736856⟩), (⟨false, 81722074983648709⟩, ⟨false, 236623840270072851⟩), (⟨false, 83161047096490304⟩, ⟨false, 231878521677535305⟩), (⟨false, 84394248659188689⟩, ⟨false, 227364821672551429⟩), (⟨false, 85446571070577438⟩, ⟨false, 223067616251035640⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨2609, 3072⟩, [⟨false, 81793135736709733⟩, ⟨false, 76276815810279002⟩, ⟨false, 71154668686939626⟩, ⟨false, 66397579788645846⟩, ⟨false, 61978628786826937⟩]⟩,
      some ⟨⟨2609, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10653855834658296⟩, ⟨false, 10507403078341031⟩, ⟨false, 10363374659986409⟩, ⟨false, 10221726647756315⟩, ⟨false, 10082415945720153⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S09G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ ⟨463645013, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5893394064541435265⟩ ⟨12987, 50000⟩ ⟨1, 1⟩ supTailN15To19S09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S09G0B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 734407210201852403⟩, ⟨false, 734407210201852403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S09G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 734407210201852403⟩, ⟨false, 734407210201852403⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S09G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S09G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ supTailN15To19S09G0B0.c ⟨⟨false, 5591669297343207834⟩, ⟨false, 5591669297343207834⟩⟩ ⟨⟨false, 39673860717968176425⟩, ⟨false, 39673860717968176425⟩⟩ ⟨⟨false, 467814979806791525⟩, ⟨false, 467814979806791525⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S09G0B0.highPanels))) = []))))))
    supTailN15To19S09G0B0_fin

private theorem supTailN15To19S09G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨577, 160⟩ ⟨77, 20⟩ ⟨51, 5⟩ ⟨463645013, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5893394064541435265⟩ supTailN15To19S09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S09G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S09G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip09_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip09 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip09_head supTailN15To19Strip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S09G0] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN15To19Strip10_dbase :
    computeStripDBaseHi supTailN15To19Strip10.rhoLo supTailN15To19Strip10.rhoHi supTailN15To19Strip10.R
      supTailN15To19Strip10.bRhoHiHi supTailN15To19Strip10.bRhoLoHi supTailN15To19Strip10.sRhoLo = some ⟨false, 6591045267148109162⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip10_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip10 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S10G0_head :
    checkSupportHGroupHeader ⟨347, 80⟩ supTailN15To19S10G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S10G0B0_bds :
    computeSubcellBounds ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩ ⟨false, 6591045267148109162⟩
      ⟨11527, 50000⟩ ⟨61527, 100000⟩ supTailN15To19S10G0B0 =
      some (⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩, ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩, ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩, ⟨⟨false, 829542979543235986⟩, ⟨false, 829542979543235986⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c
      ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 829542979543235986⟩, ⟨false, 829542979543235986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 80431955997176166⟩, ⟨false, 246088827212803485⟩), (⟨false, 82438450343999727⟩, ⟨false, 241348822289769959⟩), (⟨false, 84211721194080543⟩, ⟨false, 236823329670219441⟩), (⟨false, 85773226460928281⟩, ⟨false, 232500501996862052⟩), (⟨false, 87142642369898949⟩, ⟨false, 228366981622577773⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c
      ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S10G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨7191, 8192⟩, [⟨false, 91949227096234218⟩, ⟨false, 86073047029124394⟩, ⟨false, 80595961680611793⟩, ⟨false, 75489945661605498⟩, ⟨false, 70728847332387751⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c
      ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S10G0B0.highPanels =
      [some ⟨⟨7191, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7097917367641682⟩, ⟨false, 7006723206792327⟩, ⟨false, 6916855920807018⟩, ⟨false, 6828294841677126⟩, ⟨false, 6741019635811214⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨11527, 50000⟩ ⟨61527, 100000⟩ supTailN15To19S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 80431955997176166⟩, ⟨false, 246088827212803485⟩), (⟨false, 82438450343999727⟩, ⟨false, 241348822289769959⟩), (⟨false, 84211721194080543⟩, ⟨false, 236823329670219441⟩), (⟨false, 85773226460928281⟩, ⟨false, 232500501996862052⟩), (⟨false, 87142642369898949⟩, ⟨false, 228366981622577773⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨7191, 8192⟩, [⟨false, 91949227096234218⟩, ⟨false, 86073047029124394⟩, ⟨false, 80595961680611793⟩, ⟨false, 75489945661605498⟩, ⟨false, 70728847332387751⟩]⟩,
      some ⟨⟨7191, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7097917367641682⟩, ⟨false, 7006723206792327⟩, ⟨false, 6916855920807018⟩, ⟨false, 6828294841677126⟩, ⟨false, 6741019635811214⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S10G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6591045267148109162⟩ ⟨11527, 50000⟩ ⟨61527, 100000⟩ supTailN15To19S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S10G0B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 829542979543235986⟩, ⟨false, 829542979543235986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S10G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 829542979543235986⟩, ⟨false, 829542979543235986⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S10G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S10G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G0B0.c ⟨⟨false, 5710155040371653498⟩, ⟨false, 5710155040371653498⟩⟩ ⟨⟨false, 47411853960925772198⟩, ⟨false, 47411853960925772198⟩⟩ ⟨⟨false, 596867655048320016⟩, ⟨false, 596867655048320016⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S10G0B0.highPanels))) = []))))))
    supTailN15To19S10G0B0_fin

private theorem supTailN15To19S10G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6591045267148109162⟩ supTailN15To19S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S10G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S10G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S10G1_head :
    checkSupportHGroupHeader ⟨347, 80⟩ supTailN15To19S10G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S10G1B0_bds :
    computeSubcellBounds ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩ ⟨false, 6591045267148109162⟩
      ⟨61527, 100000⟩ ⟨1, 1⟩ supTailN15To19S10G1B0 =
      some (⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩, ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩, ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩, ⟨⟨false, 825038418387439761⟩, ⟨false, 825038418387439761⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c
      ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 825038418387439761⟩, ⟨false, 825038418387439761⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S10G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 78334381752366290⟩, ⟨false, 260986274717776013⟩), (⟨false, 80078098636489449⟩, ⟨false, 255921496152875563⟩), (⟨false, 81580595327154915⟩, ⟨false, 251088614043459910⟩), (⟨false, 82864091505831485⟩, ⟨false, 246473788681641841⟩), (⟨false, 83948946167930425⟩, ⟨false, 242063787260917920⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c
      ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S10G1B0.highPanels =
      [some ⟨⟨2, 5⟩, ⟨7891, 9216⟩, [⟨false, 88744001464001856⟩, ⟨false, 83560196245474364⟩, ⟨false, 78693995718759590⟩, ⟨false, 74125656473200335⟩, ⟨false, 69836316227957854⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c
      ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S10G1B0.highPanels =
      [some ⟨⟨7891, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9643997576980287⟩, ⟨false, 9507732704590032⟩, ⟨false, 9373675079127793⟩, ⟨false, 9241786091898354⟩, ⟨false, 9112027840744277⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S10G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨61527, 100000⟩ ⟨1, 1⟩ supTailN15To19S10G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 78334381752366290⟩, ⟨false, 260986274717776013⟩), (⟨false, 80078098636489449⟩, ⟨false, 255921496152875563⟩), (⟨false, 81580595327154915⟩, ⟨false, 251088614043459910⟩), (⟨false, 82864091505831485⟩, ⟨false, 246473788681641841⟩), (⟨false, 83948946167930425⟩, ⟨false, 242063787260917920⟩)]⟩]
      [some ⟨⟨2, 5⟩, ⟨7891, 9216⟩, [⟨false, 88744001464001856⟩, ⟨false, 83560196245474364⟩, ⟨false, 78693995718759590⟩, ⟨false, 74125656473200335⟩, ⟨false, 69836316227957854⟩]⟩,
      some ⟨⟨7891, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9643997576980287⟩, ⟨false, 9507732704590032⟩, ⟨false, 9373675079127793⟩, ⟨false, 9241786091898354⟩, ⟨false, 9112027840744277⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S10G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6591045267148109162⟩ ⟨61527, 100000⟩ ⟨1, 1⟩ supTailN15To19S10G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S10G1B0_bds supTailN15To19Sl02_a0_eq supTailN15To19Sl02_endN_eq supTailN15To19Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 825038418387439761⟩, ⟨false, 825038418387439761⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S10G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S10G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 825038418387439761⟩, ⟨false, 825038418387439761⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S10G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S10G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S10G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S10G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S10G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ supTailN15To19S10G1B0.c ⟨⟨false, 6076614991637006442⟩, ⟨false, 6076614991637006442⟩⟩ ⟨⟨false, 50007139362656261426⟩, ⟨false, 50007139362656261426⟩⟩ ⟨⟨false, 590403066553404995⟩, ⟨false, 590403066553404995⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S10G1B0.highPanels))) = []))))))
    supTailN15To19S10G1B0_fin

private theorem supTailN15To19S10G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨77, 20⟩ ⟨347, 80⟩ ⟨447, 40⟩ ⟨42035729, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6591045267148109162⟩ supTailN15To19S10G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S10G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S10G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S10G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip10_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip10_head supTailN15To19Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S10G0, supTailN15To19S10G1] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S10G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S10G1_ok
    | tail _ hgrp =>
      nomatch hgrp

end BerryEsseen
