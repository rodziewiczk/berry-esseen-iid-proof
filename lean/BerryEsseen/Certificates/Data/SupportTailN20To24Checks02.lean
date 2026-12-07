module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN20To24Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `20 ≤ n ≤ 24` on `[19/10, 13/2]` (`R = 2r + 5/2`) — Kernel Verification (Slice 02)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN20To24Sl02_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl02_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Sl02_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip10_dbase :
    computeStripDBaseHi supTailN20To24Strip10.rhoLo supTailN20To24Strip10.rhoHi supTailN20To24Strip10.R
      supTailN20To24Strip10.bRhoHiHi supTailN20To24Strip10.bRhoLoHi supTailN20To24Strip10.sRhoLo = some ⟨false, 7170538079226657159⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip10_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip10 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S10G0_head :
    checkSupportHGroupHeader ⟨191, 40⟩ supTailN20To24S10G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S10G0B0_bds :
    computeSubcellBounds ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩ ⟨false, 7170538079226657159⟩
      ⟨10471, 50000⟩ ⟨60471, 100000⟩ supTailN20To24S10G0B0 =
      some (⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩, ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩, ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩, ⟨⟨false, 914508431683254467⟩, ⟨false, 914508431683254467⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c
      ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 914508431683254467⟩, ⟨false, 914508431683254467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 79055531230271051⟩, ⟨false, 231144583518628774⟩), (⟨false, 80443685982622627⟩, ⟨false, 227671928507407176⟩), (⟨false, 81699042382636923⟩, ⟨false, 224322582342321630⟩), (⟨false, 82831440796283519⟩, ⟨false, 221092262825732627⟩), (⟨false, 83850138831254855⟩, ⟨false, 217973865213441145⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c
      ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S10G0B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨7155, 8192⟩, [⟨false, 90313440855660469⟩, ⟨false, 85596867940287942⟩, ⟨false, 81145028990280046⟩, ⟨false, 76942482701188520⟩, ⟨false, 72974709400114878⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c
      ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S10G0B0.highPanels =
      [some ⟨⟨7155, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7729258859523423⟩, ⟨false, 7660242074109315⟩, ⟨false, 7591950783778425⟩, ⟨false, 7524376745752509⟩, ⟨false, 7457511814659401⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨10471, 50000⟩ ⟨60471, 100000⟩ supTailN20To24S10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7, 20⟩, [(⟨false, 79055531230271051⟩, ⟨false, 231144583518628774⟩), (⟨false, 80443685982622627⟩, ⟨false, 227671928507407176⟩), (⟨false, 81699042382636923⟩, ⟨false, 224322582342321630⟩), (⟨false, 82831440796283519⟩, ⟨false, 221092262825732627⟩), (⟨false, 83850138831254855⟩, ⟨false, 217973865213441145⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨7155, 8192⟩, [⟨false, 90313440855660469⟩, ⟨false, 85596867940287942⟩, ⟨false, 81145028990280046⟩, ⟨false, 76942482701188520⟩, ⟨false, 72974709400114878⟩]⟩,
      some ⟨⟨7155, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7729258859523423⟩, ⟨false, 7660242074109315⟩, ⟨false, 7591950783778425⟩, ⟨false, 7524376745752509⟩, ⟨false, 7457511814659401⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S10G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7170538079226657159⟩ ⟨10471, 50000⟩ ⟨60471, 100000⟩ supTailN20To24S10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S10G0B0_bds supTailN20To24Sl02_a0_eq supTailN20To24Sl02_endN_eq supTailN20To24Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 914508431683254467⟩, ⟨false, 914508431683254467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S10G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 914508431683254467⟩, ⟨false, 914508431683254467⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S10G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S10G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G0B0.c ⟨⟨false, 6202383347548500746⟩, ⟨false, 6202383347548500746⟩⟩ ⟨⟨false, 57332045553135747615⟩, ⟨false, 57332045553135747615⟩⟩ ⟨⟨false, 725396888060438843⟩, ⟨false, 725396888060438843⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S10G0B0.highPanels))) = []))))))
    supTailN20To24S10G0B0_fin

private theorem supTailN20To24S10G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7170538079226657159⟩ supTailN20To24S10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S10G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S10G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN20To24S10G1_head :
    checkSupportHGroupHeader ⟨191, 40⟩ supTailN20To24S10G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S10G1B0_bds :
    computeSubcellBounds ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩ ⟨false, 7170538079226657159⟩
      ⟨60471, 100000⟩ ⟨1, 1⟩ supTailN20To24S10G1B0 =
      some (⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩, ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩, ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩, ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G1B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c
      ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S10G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨4281, 12800⟩, [(⟨false, 59109459236757770⟩, ⟨false, 237104196384167857⟩), (⟨false, 60354423810486721⟩, ⟨false, 233981447420233320⟩), (⟨false, 61497538811347485⟩, ⟨false, 230951560308814277⟩), (⟨false, 62544761093508851⟩, ⟨false, 228011056975405701⟩), (⟨false, 63501648998167985⟩, ⟨false, 225156587997744720⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G1B0_low1 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c
      ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S10G1B0.lowPanels =
      [some ⟨⟨4281, 12800⟩, ⟨19, 50⟩, [(⟨false, 17353487876956155⟩, ⟨false, 9003679969846587⟩), (⟨false, 17257941235823894⟩, ⟨false, 8399369099279622⟩), (⟨false, 17125837002913737⟩, ⟨false, 7836037093984973⟩), (⟨false, 16961461070887546⟩, ⟨false, 7310885094310791⟩), (⟨false, 16768730238576175⟩, ⟨false, 6821306298280944⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G1B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c
      ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S10G1B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨7859, 9216⟩, [⟨false, 86495632468444667⟩, ⟨false, 82272618445642909⟩, ⟨false, 78266710006886797⟩, ⟨false, 74466417508494185⟩, ⟨false, 70860870575071011⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G1B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c
      ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S10G1B0.highPanels =
      [some ⟨⟨7859, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9994587378074883⟩, ⟨false, 9882865151596052⟩, ⟨false, 9772603323102643⟩, ⟨false, 9663781147691423⟩, ⟨false, 9556378189367259⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S10G1B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨60471, 100000⟩ ⟨1, 1⟩ supTailN20To24S10G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨4281, 12800⟩, [(⟨false, 59109459236757770⟩, ⟨false, 237104196384167857⟩), (⟨false, 60354423810486721⟩, ⟨false, 233981447420233320⟩), (⟨false, 61497538811347485⟩, ⟨false, 230951560308814277⟩), (⟨false, 62544761093508851⟩, ⟨false, 228011056975405701⟩), (⟨false, 63501648998167985⟩, ⟨false, 225156587997744720⟩)]⟩,
      some ⟨⟨4281, 12800⟩, ⟨19, 50⟩, [(⟨false, 17353487876956155⟩, ⟨false, 9003679969846587⟩), (⟨false, 17257941235823894⟩, ⟨false, 8399369099279622⟩), (⟨false, 17125837002913737⟩, ⟨false, 7836037093984973⟩), (⟨false, 16961461070887546⟩, ⟨false, 7310885094310791⟩), (⟨false, 16768730238576175⟩, ⟨false, 6821306298280944⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨7859, 9216⟩, [⟨false, 86495632468444667⟩, ⟨false, 82272618445642909⟩, ⟨false, 78266710006886797⟩, ⟨false, 74466417508494185⟩, ⟨false, 70860870575071011⟩]⟩,
      some ⟨⟨7859, 9216⟩, ⟨1023, 1024⟩, [⟨false, 9994587378074883⟩, ⟨false, 9882865151596052⟩, ⟨false, 9772603323102643⟩, ⟨false, 9663781147691423⟩, ⟨false, 9556378189367259⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S10G1B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7170538079226657159⟩ ⟨60471, 100000⟩ ⟨1, 1⟩ supTailN20To24S10G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S10G1B0_bds supTailN20To24Sl02_a0_eq supTailN20To24Sl02_endN_eq supTailN20To24Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S10G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S10G1B0_low0 (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S10G1B0.lowPanels)) (congrArg₂ List.append supTailN20To24S10G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 910145969803011571⟩, ⟨false, 910145969803011571⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S10G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S10G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S10G1B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S10G1B0.highPanels)) (congrArg₂ List.append supTailN20To24S10G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ supTailN20To24S10G1B0.c ⟨⟨false, 6571489331749508406⟩, ⟨false, 6571489331749508406⟩⟩ ⟨⟨false, 60212996395611710050⟩, ⟨false, 60212996395611710050⟩⟩ ⟨⟨false, 718492701401334367⟩, ⟨false, 718492701401334367⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S10G1B0.highPanels))) = []))))))
    supTailN20To24S10G1B0_fin

private theorem supTailN20To24S10G1_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨21, 5⟩ ⟨191, 40⟩ ⟨241, 20⟩ ⟨387415539, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7170538079226657159⟩ supTailN20To24S10G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S10G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S10G1B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S10G1B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip10_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip10 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip10_head supTailN20To24Strip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S10G0, supTailN20To24S10G1] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S10G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN20To24S10G1_ok
    | tail _ hgrp =>
      nomatch hgrp

private theorem supTailN20To24Strip11_dbase :
    computeStripDBaseHi supTailN20To24Strip11.rhoLo supTailN20To24Strip11.rhoHi supTailN20To24Strip11.R
      supTailN20To24Strip11.bRhoHiHi supTailN20To24Strip11.bRhoLoHi supTailN20To24Strip11.sRhoLo = some ⟨false, 7892722141314408027⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip11_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip11 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S11G0_head :
    checkSupportHGroupHeader ⟨107, 20⟩ supTailN20To24S11G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S11G0B0_bds :
    computeSubcellBounds ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ ⟨350826333, 1000000000⟩ ⟨false, 7892722141314408027⟩
      ⟨18691, 100000⟩ ⟨1, 1⟩ supTailN20To24S11G0B0 =
      some (⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩, ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩, ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩, ⟨⟨false, 1025809004623074135⟩, ⟨false, 1025809004623074135⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S11G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c
      ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1025809004623074135⟩, ⟨false, 1025809004623074135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S11G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 86520951328227649⟩, ⟨false, 270934913186932057⟩), (⟨false, 88301510018006289⟩, ⟨false, 267110763863433210⟩), (⟨false, 89940147890279761⟩, ⟨false, 263415134932157579⟩), (⟨false, 91445988024843025⟩, ⟨false, 259841157412688298⟩), (⟨false, 92827341518244210⟩, ⟨false, 256383708279032496⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S11G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c
      ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S11G0B0.highPanels =
      [some ⟨⟨41, 100⟩, ⟨949, 1152⟩, [⟨false, 88396471314269313⟩, ⟨false, 84728893607182802⟩, ⟨false, 81217402521372129⟩, ⟨false, 77855234257114369⟩, ⟨false, 74635921972469780⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S11G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c
      ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S11G0B0.highPanels =
      [some ⟨⟨949, 1152⟩, ⟨1023, 1024⟩, [⟨false, 13723056717738344⟩, ⟨false, 13540016214405506⟩, ⟨false, 13359779774623428⟩, ⟨false, 13182300888699317⟩, ⟨false, 13007533856360128⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S11G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ ⟨350826333, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨18691, 100000⟩ ⟨1, 1⟩ supTailN20To24S11G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 86520951328227649⟩, ⟨false, 270934913186932057⟩), (⟨false, 88301510018006289⟩, ⟨false, 267110763863433210⟩), (⟨false, 89940147890279761⟩, ⟨false, 263415134932157579⟩), (⟨false, 91445988024843025⟩, ⟨false, 259841157412688298⟩), (⟨false, 92827341518244210⟩, ⟨false, 256383708279032496⟩)]⟩]
      [some ⟨⟨41, 100⟩, ⟨949, 1152⟩, [⟨false, 88396471314269313⟩, ⟨false, 84728893607182802⟩, ⟨false, 81217402521372129⟩, ⟨false, 77855234257114369⟩, ⟨false, 74635921972469780⟩]⟩,
      some ⟨⟨949, 1152⟩, ⟨1023, 1024⟩, [⟨false, 13723056717738344⟩, ⟨false, 13540016214405506⟩, ⟨false, 13359779774623428⟩, ⟨false, 13182300888699317⟩, ⟨false, 13007533856360128⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S11G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ ⟨350826333, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7892722141314408027⟩ ⟨18691, 100000⟩ ⟨1, 1⟩ supTailN20To24S11G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S11G0B0_bds supTailN20To24Sl02_a0_eq supTailN20To24Sl02_endN_eq supTailN20To24Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1025809004623074135⟩, ⟨false, 1025809004623074135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S11G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S11G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1025809004623074135⟩, ⟨false, 1025809004623074135⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S11G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S11G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S11G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S11G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S11G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ supTailN20To24S11G0B0.c ⟨⟨false, 7321051554253478298⟩, ⟨false, 7321051554253478298⟩⟩ ⟨⟨false, 74968005520798242480⟩, ⟨false, 74968005520798242480⟩⟩ ⟨⟨false, 912710977946948098⟩, ⟨false, 912710977946948098⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S11G0B0.highPanels))) = []))))))
    supTailN20To24S11G0B0_fin

private theorem supTailN20To24S11G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨191, 40⟩ ⟨107, 20⟩ ⟨66, 5⟩ ⟨350826333, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 7892722141314408027⟩ supTailN20To24S11G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S11G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S11G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S11G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip11_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip11 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip11_head supTailN20To24Strip11_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S11G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S11G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN20To24Strip12_dbase :
    computeStripDBaseHi supTailN20To24Strip12.rhoLo supTailN20To24Strip12.rhoHi supTailN20To24Strip12.R
      supTailN20To24Strip12.bRhoHiHi supTailN20To24Strip12.bRhoLoHi supTailN20To24Strip12.sRhoLo = some ⟨false, 9558509817280031613⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24Strip12_head :
    checkSupportStripHeader [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip12 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S12G0_head :
    checkSupportHGroupHeader ⟨13, 2⟩ supTailN20To24S12G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S12G0B0_bds :
    computeSubcellBounds ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ ⟨294361719, 1000000000⟩ ⟨false, 9558509817280031613⟩
      ⟨1923, 12500⟩ ⟨1, 1⟩ supTailN20To24S12G0B0 =
      some (⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩, ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩, ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩, ⟨⟨false, 1247716879192901057⟩, ⟨false, 1247716879192901057⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S12G0B0_low0 :
    evalSupportLowChunk16 [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c
      ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1247716879192901057⟩, ⟨false, 1247716879192901057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S12G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 20⟩, [(⟨false, 91871395725766434⟩, ⟨false, 306615097420644756⟩), (⟨false, 94176494437273294⟩, ⟨false, 302764697182121456⟩), (⟨false, 96339000311936629⟩, ⟨false, 299026514069538381⟩), (⟨false, 98366419088780649⟩, ⟨false, 295396639056062085⟩), (⟨false, 100265809077193003⟩, ⟨false, 291870301392686348⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S12G0B0_high0 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c
      ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN20To24S12G0B0.highPanels =
      [some ⟨⟨9, 20⟩, ⟨53, 64⟩, [⟨false, 94890161677815647⟩, ⟨false, 92032741748913497⟩, ⟨false, 89263467669814486⟩, ⟨false, 86579573993162160⟩, ⟨false, 83978383080323161⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S12G0B0_high1 :
    evalSupportHighChunk16 [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c
      ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN20To24S12G0B0.highPanels =
      [some ⟨⟨53, 64⟩, ⟨1023, 1024⟩, [⟨false, 13939021847975829⟩, ⟨false, 13796535251635550⟩, ⟨false, 13655687823606947⟩, ⟨false, 13516459317615423⟩, ⟨false, 13378829748816612⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN20To24S12G0B0_fin :
    checkSupportSubcellHeaderAndFinish [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ ⟨294361719, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨1923, 12500⟩ ⟨1, 1⟩ supTailN20To24S12G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 20⟩, [(⟨false, 91871395725766434⟩, ⟨false, 306615097420644756⟩), (⟨false, 94176494437273294⟩, ⟨false, 302764697182121456⟩), (⟨false, 96339000311936629⟩, ⟨false, 299026514069538381⟩), (⟨false, 98366419088780649⟩, ⟨false, 295396639056062085⟩), (⟨false, 100265809077193003⟩, ⟨false, 291870301392686348⟩)]⟩]
      [some ⟨⟨9, 20⟩, ⟨53, 64⟩, [⟨false, 94890161677815647⟩, ⟨false, 92032741748913497⟩, ⟨false, 89263467669814486⟩, ⟨false, 86579573993162160⟩, ⟨false, 83978383080323161⟩]⟩,
      some ⟨⟨53, 64⟩, ⟨1023, 1024⟩, [⟨false, 13939021847975829⟩, ⟨false, 13796535251635550⟩, ⟨false, 13655687823606947⟩, ⟨false, 13516459317615423⟩, ⟨false, 13378829748816612⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN20To24S12G0B0_ok :
    checkSupportSubcellSpec [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ ⟨294361719, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 9558509817280031613⟩ ⟨1923, 12500⟩ ⟨1, 1⟩ supTailN20To24S12G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN20To24S12G0B0_bds supTailN20To24Sl02_a0_eq supTailN20To24Sl02_endN_eq supTailN20To24Sl02_endH_eq
    (Eq.trans (evalSupportLowChunks_step [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1247716879192901057⟩, ⟨false, 1247716879192901057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S12G0B0.lowPanels)) (congrArg₂ List.append supTailN20To24S12G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1247716879192901057⟩, ⟨false, 1247716879192901057⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN20To24S12G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN20To24S12G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S12G0B0_high0 (Eq.trans (evalSupportHighChunks_step [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN20To24S12G0B0.highPanels)) (congrArg₂ List.append supTailN20To24S12G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ supTailN20To24S12G0B0.c ⟨⟨false, 8646911284551352320⟩, ⟨false, 8646911284551352320⟩⟩ ⟨⟨false, 109050161377149190144⟩, ⟨false, 109050161377149190144⟩⟩ ⟨⟨false, 1350306507773700983⟩, ⟨false, 1350306507773700983⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN20To24S12G0B0.highPanels))) = []))))))
    supTailN20To24S12G0B0_fin

private theorem supTailN20To24S12G0_ok :
    checkSupportHGroupSpec [20, 21, 22, 23, 24] ⟨107, 20⟩ ⟨13, 2⟩ ⟨31, 2⟩ ⟨294361719, 1000000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 9558509817280031613⟩ supTailN20To24S12G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN20To24S12G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN20To24S12G0B0] at hsc
  cases hsc with
  | head => exact supTailN20To24S12G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN20To24Strip12_ok :
    checkSupportStripSpec [20, 21, 22, 23, 24] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN20To24Strip12 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN20To24Strip12_head supTailN20To24Strip12_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN20To24S12G0] at hgrp
  cases hgrp with
  | head => exact supTailN20To24S12G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
