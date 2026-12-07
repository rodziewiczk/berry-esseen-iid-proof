module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN20

/-!
# Kernel Verification Slice `PrawitzN20Checks11` for n = 20..39 on [6/5, 19/10]

Verifies strips `prawitzN20Strip22` through `prawitzN20Strip30` (`12` cells,
`545` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN20S22C0_jsq :
    cellJsquareDI ⟨301, 200⟩ prawitzN20S22C0.zetaLo = some ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5899, 32000⟩, [(⟨false, 20435110602222856⟩, ⟨false, 111926702907860340⟩), (⟨false, 20448001186525543⟩, ⟨false, 109776012920642783⟩), (⟨false, 20433175321824807⟩, ⟨false, 107726419827321837⟩), (⟨false, 20394610300356729⟩, ⟨false, 105771696371969904⟩), (⟨false, 20335805762837479⟩, ⟨false, 103905535857647356⟩), (⟨false, 20259837876017829⟩, ⟨false, 102122385066227476⟩), (⟨false, 20169407547950499⟩, ⟨false, 100417102266209994⟩), (⟨false, 20066911636760202⟩, ⟨false, 98784923170571220⟩), (⟨false, 19954424790467755⟩, ⟨false, 97221422157489646⟩), (⟨false, 19833739696520530⟩, ⟨false, 95722496494250471⟩), (⟨false, 19706440455100521⟩, ⟨false, 94284336474372362⟩), (⟨false, 19573907784045684⟩, ⟨false, 92903402203787026⟩), (⟨false, 19437342803430920⟩, ⟨false, 91576402347567710⟩), (⟨false, 19297788150110300⟩, ⟨false, 90300474877622162⟩), (⟨false, 19156146714275294⟩, ⟨false, 89072808744556294⟩), (⟨false, 19013198258758580⟩, ⟨false, 87890526859253125⟩), (⟨false, 18869614153794774⟩, ⟨false, 86751152592553818⟩), (⟨false, 18725970434894160⟩, ⟨false, 85652375503593583⟩), (⟨false, 18582763701328149⟩, ⟨false, 84592044506036495⟩), (⟨false, 18440466013234010⟩, ⟨false, 83568140110591451⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C0.lowPanels =
      [some ⟨⟨5899, 32000⟩, ⟨13, 50⟩, [(⟨false, 5504124468642409⟩, ⟨false, 3025674970487571⟩), (⟨false, 4999886101499486⟩, ⟨false, 2613550061159269⟩), (⟨false, 4537477555789024⟩, ⟨false, 2259653947287922⟩), (⟨false, 4114740167380148⟩, ⟨false, 1955464084934795⟩), (⟨false, 3729267484562414⟩, ⟨false, 1693747995791795⟩), (⟨false, 3378531097045011⟩, ⟨false, 1468361720994428⟩), (⟨false, 3059972604501085⟩, ⟨false, 1274080690992981⟩), (⟨false, 2771069494819968⟩, ⟨false, 1106457659854456⟩), (⟨false, 2509381034514813⟩, ⟨false, 961703256329276⟩), (⟨false, 2272578951982936⟩, ⟨false, 836585452266670⟩), (⟨false, 2057269714118149⟩, ⟨false, 728344868767188⟩), (⟨false, 1857886210255979⟩, ⟨false, 634623354246303⟩), (⟨false, 1679239763532674⟩, ⟨false, 553403694805310⟩), (⟨false, 1519048201966728⟩, ⟨false, 482958671160362⟩), (⟨false, 1375294681006204⟩, ⟨false, 421807970386294⟩), (⟨false, 1246194655337598⟩, ⟨false, 368681705207761⟩), (⟨false, 1130167350536193⟩, ⟨false, 322489497027161⟩), (⟨false, 1025811053357426⟩, ⟨false, 282294248340591⟩), (⟨false, 931881653403725⟩, ⟨false, 247289871459828⟩), (⟨false, 847273962289462⟩, ⟨false, 216782358323003⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3447, 4096⟩, [⟨false, 3236472600658100⟩, ⟨false, 2813187967428950⟩, ⟨false, 2457648877171564⟩, ⟨false, 2157032293726468⟩, ⟨false, 1901279942086621⟩, ⟨false, 1682436785157405⟩, ⟨false, 1494162029844977⟩, ⟨false, 1331364351495724⟩, ⟨false, 1189927349065535⟩, ⟨false, 1066501125057563⟩, ⟨false, 957799246026465⟩, ⟨false, 862065237349407⟩, ⟨false, 777744408945305⟩, ⟨false, 703188735109821⟩, ⟨false, 637030358757322⟩, ⟨false, 578127964680654⟩, ⟨false, 525524322053340⟩, ⟨false, 478412512653452⟩, ⟨false, 436108945343578⟩, ⟨false, 398031696783465⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C0.highPanels =
      [some ⟨⟨3447, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7823959412249426⟩, ⟨false, 7634516831956437⟩, ⟨false, 7454075336871243⟩, ⟨false, 7282156903837700⟩, ⟨false, 7118311106410327⟩, ⟨false, 6962113444377490⟩, ⟨false, 6813163777486664⟩, ⟨false, 6671084856722440⟩, ⟨false, 6535520946921172⟩, ⟨false, 6406136534910613⟩, ⟨false, 6282615117740439⟩, ⟨false, 6164658065921977⟩, ⟨false, 6051983556924603⟩, ⟨false, 5944325574483558⟩, ⟨false, 5841432969561022⟩, ⟨false, 5743068579070320⟩, ⟨false, 5649008398723660⟩, ⟨false, 5559040806597740⟩, ⟨false, 5472965834230267⟩, ⟨false, 5390594482264677⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨5899, 32000⟩, [(⟨false, 20435110602222856⟩, ⟨false, 111926702907860340⟩), (⟨false, 20448001186525543⟩, ⟨false, 109776012920642783⟩), (⟨false, 20433175321824807⟩, ⟨false, 107726419827321837⟩), (⟨false, 20394610300356729⟩, ⟨false, 105771696371969904⟩), (⟨false, 20335805762837479⟩, ⟨false, 103905535857647356⟩), (⟨false, 20259837876017829⟩, ⟨false, 102122385066227476⟩), (⟨false, 20169407547950499⟩, ⟨false, 100417102266209994⟩), (⟨false, 20066911636760202⟩, ⟨false, 98784923170571220⟩), (⟨false, 19954424790467755⟩, ⟨false, 97221422157489646⟩), (⟨false, 19833739696520530⟩, ⟨false, 95722496494250471⟩), (⟨false, 19706440455100521⟩, ⟨false, 94284336474372362⟩), (⟨false, 19573907784045684⟩, ⟨false, 92903402203787026⟩), (⟨false, 19437342803430920⟩, ⟨false, 91576402347567710⟩), (⟨false, 19297788150110300⟩, ⟨false, 90300474877622162⟩), (⟨false, 19156146714275294⟩, ⟨false, 89072808744556294⟩), (⟨false, 19013198258758580⟩, ⟨false, 87890526859253125⟩), (⟨false, 18869614153794774⟩, ⟨false, 86751152592553818⟩), (⟨false, 18725970434894160⟩, ⟨false, 85652375503593583⟩), (⟨false, 18582763701328149⟩, ⟨false, 84592044506036495⟩), (⟨false, 18440466013234010⟩, ⟨false, 83568140110591451⟩)]⟩,
      some ⟨⟨5899, 32000⟩, ⟨13, 50⟩, [(⟨false, 5504124468642409⟩, ⟨false, 3025674970487571⟩), (⟨false, 4999886101499486⟩, ⟨false, 2613550061159269⟩), (⟨false, 4537477555789024⟩, ⟨false, 2259653947287922⟩), (⟨false, 4114740167380148⟩, ⟨false, 1955464084934795⟩), (⟨false, 3729267484562414⟩, ⟨false, 1693747995791795⟩), (⟨false, 3378531097045011⟩, ⟨false, 1468361720994428⟩), (⟨false, 3059972604501085⟩, ⟨false, 1274080690992981⟩), (⟨false, 2771069494819968⟩, ⟨false, 1106457659854456⟩), (⟨false, 2509381034514813⟩, ⟨false, 961703256329276⟩), (⟨false, 2272578951982936⟩, ⟨false, 836585452266670⟩), (⟨false, 2057269714118149⟩, ⟨false, 728344868767188⟩), (⟨false, 1857886210255979⟩, ⟨false, 634623354246303⟩), (⟨false, 1679239763532674⟩, ⟨false, 553403694805310⟩), (⟨false, 1519048201966728⟩, ⟨false, 482958671160362⟩), (⟨false, 1375294681006204⟩, ⟨false, 421807970386294⟩), (⟨false, 1246194655337598⟩, ⟨false, 368681705207761⟩), (⟨false, 1130167350536193⟩, ⟨false, 322489497027161⟩), (⟨false, 1025811053357426⟩, ⟨false, 282294248340591⟩), (⟨false, 931881653403725⟩, ⟨false, 247289871459828⟩), (⟨false, 847273962289462⟩, ⟨false, 216782358323003⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3447, 4096⟩, [⟨false, 3236472600658100⟩, ⟨false, 2813187967428950⟩, ⟨false, 2457648877171564⟩, ⟨false, 2157032293726468⟩, ⟨false, 1901279942086621⟩, ⟨false, 1682436785157405⟩, ⟨false, 1494162029844977⟩, ⟨false, 1331364351495724⟩, ⟨false, 1189927349065535⟩, ⟨false, 1066501125057563⟩, ⟨false, 957799246026465⟩, ⟨false, 862065237349407⟩, ⟨false, 777744408945305⟩, ⟨false, 703188735109821⟩, ⟨false, 637030358757322⟩, ⟨false, 578127964680654⟩, ⟨false, 525524322053340⟩, ⟨false, 478412512653452⟩, ⟨false, 436108945343578⟩, ⟨false, 398031696783465⟩]⟩,
      some ⟨⟨3447, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7823959412249426⟩, ⟨false, 7634516831956437⟩, ⟨false, 7454075336871243⟩, ⟨false, 7282156903837700⟩, ⟨false, 7118311106410327⟩, ⟨false, 6962113444377490⟩, ⟨false, 6813163777486664⟩, ⟨false, 6671084856722440⟩, ⟨false, 6535520946921172⟩, ⟨false, 6406136534910613⟩, ⟨false, 6282615117740439⟩, ⟨false, 6164658065921977⟩, ⟨false, 6051983556924603⟩, ⟨false, 5944325574483558⟩, ⟨false, 5841432969561022⟩, ⟨false, 5743068579070320⟩, ⟨false, 5649008398723660⟩, ⟨false, 5559040806597740⟩, ⟨false, 5472965834230267⟩, ⟨false, 5390594482264677⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S22C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S22C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C0.hHi prawitzN20S22C0.c ⟨⟨false, 49430055573231112⟩, ⟨false, 49430055573231114⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C0.highPanels = []))))))
    prawitzN20S22C0_fin

theorem prawitzN20S22C0_ok :
    checkHCellSpec [20] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C0 = true :=
  checkHCellSpec_of_cons prawitzN20S22C0_20To39_ok

private theorem prawitzN20S22C1_jsq :
    cellJsquareDI ⟨301, 200⟩ prawitzN20S22C1.zetaLo = some ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1983, 12800⟩, [(⟨false, 14943703141186708⟩, ⟨false, 108849691950866480⟩), (⟨false, 15127425203808941⟩, ⟨false, 107088696017602728⟩), (⟨false, 15285618820795162⟩, ⟨false, 105392101217056802⟩), (⟨false, 15420534791315256⟩, ⟨false, 103756841134382673⟩), (⟨false, 15534243836638199⟩, ⟨false, 102180199806072261⟩), (⟨false, 15628668219019987⟩, ⟨false, 100659227036505198⟩), (⟨false, 15705548909246170⟩, ⟨false, 99191317230616038⟩), (⟨false, 15766492723087710⟩, ⟨false, 97774004650740247⟩), (⟨false, 15812979264185031⟩, ⟨false, 96404958283949593⟩), (⟨false, 15846367812566288⟩, ⟨false, 95081965421471707⟩), (⟨false, 15867906689562047⟩, ⟨false, 93802933064945667⟩), (⟨false, 15878741908181588⟩, ⟨false, 92565878472079861⟩), (⟨false, 15879925162877071⟩, ⟨false, 91368943074052680⟩), (⟨false, 15872421208579865⟩, ⟨false, 90210539901506538⟩), (⟨false, 15857114675153191⟩, ⟨false, 89088776502402403⟩), (⟨false, 15834816359943678⟩, ⟨false, 88002051215793264⟩), (⟨false, 15806269037911753⟩, ⟨false, 86948844600484166⟩), (⟨false, 15772152825856830⟩, ⟨false, 85927716033646185⟩), (⟨false, 15733105384400191⟩, ⟨false, 84937297528296805⟩), (⟨false, 15689693755627303⟩, ⟨false, 83976287844100433⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C1.lowPanels =
      [some ⟨⟨1983, 12800⟩, ⟨13, 50⟩, [(⟨false, 9358200162770528⟩, ⟨false, 7720295637418205⟩), (⟨false, 8716755375598667⟩, ⟨false, 6891198666934556⟩), (⟨false, 8112188127691961⟩, ⟨false, 6157561528587811⟩), (⟨false, 7544289450588120⟩, ⟨false, 5507579062065408⟩), (⟨false, 7012309491650317⟩, ⟨false, 4931010791102977⟩), (⟨false, 6515114152766314⟩, ⟨false, 4418960007282260⟩), (⟨false, 6051306392072651⟩, ⟨false, 3963685788769706⟩), (⟨false, 5619319557452206⟩, ⟨false, 3558442819225449⟩), (⟨false, 5217488633961669⟩, ⟨false, 3197344701739411⟩), (⟨false, 4844104095709000⟩, ⟨false, 2875247154433122⟩), (⟨false, 4497452098067821⟩, ⟨false, 2587648051710156⟩), (⟨false, 4175843981845639⟩, ⟨false, 2330601757409589⟩), (⟨false, 3876342496123497⟩, ⟨false, 2100645599345336⟩), (⟨false, 3596889499583065⟩, ⟨false, 1894736672176026⟩), (⟨false, 3338830388254415⟩, ⟨false, 1710197438248714⟩), (⟨false, 3100446650428018⟩, ⟨false, 1544668833120676⟩), (⟨false, 2880166578020148⟩, ⟨false, 1396069781459450⟩), (⟨false, 2676551285880242⟩, ⟨false, 1262562196241112⟩), (⟨false, 2488282325532404⟩, ⟨false, 1142520674836723⟩), (⟨false, 2314150666660874⟩, ⟨false, 1034506224043353⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3447, 4096⟩, [⟨false, 3289804327566142⟩, ⟨false, 2851503967327296⟩, ⟨false, 2484382491254125⟩, ⟨false, 2174945152050472⟩, ⟨false, 1912579755637017⟩, ⟨false, 1688877514451542⟩, ⟨false, 1497127975399815⟩, ⟨false, 1331940055616666⟩, ⟨false, 1188955264636304⟩, ⟨false, 1064628914903085⟩, ⟨false, 956061907636599⟩, ⟨false, 860870454611500⟩, ⟨false, 777084482734147⟩, ⟨false, 703067890661269⟩, ⟨false, 637455573994779⟩, ⟨false, 579088853181670⟩, ⟨false, 526998787753358⟩, ⟨false, 480409833836064⟩, ⟨false, 438624150450883⟩, ⟨false, 401048315500785⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C1.highPanels =
      [some ⟨⟨3447, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7940388872915257⟩, ⟨false, 7750903081682892⟩, ⟨false, 7570185430497033⟩, ⟨false, 7397782779372978⟩, ⟨false, 7233267411443661⟩, ⟨false, 7076235538335897⟩, ⟨false, 6926305896071776⟩, ⟨false, 6783118425886897⟩, ⟨false, 6646333034711874⟩, ⟨false, 6515628430395458⟩, ⟨false, 6390701027058009⟩, ⟨false, 6271263916254498⟩, ⟨false, 6157045899897904⟩, ⟨false, 6047790581148193⟩, ⟨false, 5943255509709984⟩, ⟨false, 5843211378204740⟩, ⟨false, 5747441266491811⟩, ⟨false, 5655739931007838⟩, ⟨false, 5567913136376743⟩, ⟨false, 5483777026713648⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1983, 12800⟩, [(⟨false, 14943703141186708⟩, ⟨false, 108849691950866480⟩), (⟨false, 15127425203808941⟩, ⟨false, 107088696017602728⟩), (⟨false, 15285618820795162⟩, ⟨false, 105392101217056802⟩), (⟨false, 15420534791315256⟩, ⟨false, 103756841134382673⟩), (⟨false, 15534243836638199⟩, ⟨false, 102180199806072261⟩), (⟨false, 15628668219019987⟩, ⟨false, 100659227036505198⟩), (⟨false, 15705548909246170⟩, ⟨false, 99191317230616038⟩), (⟨false, 15766492723087710⟩, ⟨false, 97774004650740247⟩), (⟨false, 15812979264185031⟩, ⟨false, 96404958283949593⟩), (⟨false, 15846367812566288⟩, ⟨false, 95081965421471707⟩), (⟨false, 15867906689562047⟩, ⟨false, 93802933064945667⟩), (⟨false, 15878741908181588⟩, ⟨false, 92565878472079861⟩), (⟨false, 15879925162877071⟩, ⟨false, 91368943074052680⟩), (⟨false, 15872421208579865⟩, ⟨false, 90210539901506538⟩), (⟨false, 15857114675153191⟩, ⟨false, 89088776502402403⟩), (⟨false, 15834816359943678⟩, ⟨false, 88002051215793264⟩), (⟨false, 15806269037911753⟩, ⟨false, 86948844600484166⟩), (⟨false, 15772152825856830⟩, ⟨false, 85927716033646185⟩), (⟨false, 15733105384400191⟩, ⟨false, 84937297528296805⟩), (⟨false, 15689693755627303⟩, ⟨false, 83976287844100433⟩)]⟩,
      some ⟨⟨1983, 12800⟩, ⟨13, 50⟩, [(⟨false, 9358200162770528⟩, ⟨false, 7720295637418205⟩), (⟨false, 8716755375598667⟩, ⟨false, 6891198666934556⟩), (⟨false, 8112188127691961⟩, ⟨false, 6157561528587811⟩), (⟨false, 7544289450588120⟩, ⟨false, 5507579062065408⟩), (⟨false, 7012309491650317⟩, ⟨false, 4931010791102977⟩), (⟨false, 6515114152766314⟩, ⟨false, 4418960007282260⟩), (⟨false, 6051306392072651⟩, ⟨false, 3963685788769706⟩), (⟨false, 5619319557452206⟩, ⟨false, 3558442819225449⟩), (⟨false, 5217488633961669⟩, ⟨false, 3197344701739411⟩), (⟨false, 4844104095709000⟩, ⟨false, 2875247154433122⟩), (⟨false, 4497452098067821⟩, ⟨false, 2587648051710156⟩), (⟨false, 4175843981845639⟩, ⟨false, 2330601757409589⟩), (⟨false, 3876342496123497⟩, ⟨false, 2100645599345336⟩), (⟨false, 3596889499583065⟩, ⟨false, 1894736672176026⟩), (⟨false, 3338830388254415⟩, ⟨false, 1710197438248714⟩), (⟨false, 3100446650428018⟩, ⟨false, 1544668833120676⟩), (⟨false, 2880166578020148⟩, ⟨false, 1396069781459450⟩), (⟨false, 2676551285880242⟩, ⟨false, 1262562196241112⟩), (⟨false, 2488282325532404⟩, ⟨false, 1142520674836723⟩), (⟨false, 2314150666660874⟩, ⟨false, 1034506224043353⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3447, 4096⟩, [⟨false, 3289804327566142⟩, ⟨false, 2851503967327296⟩, ⟨false, 2484382491254125⟩, ⟨false, 2174945152050472⟩, ⟨false, 1912579755637017⟩, ⟨false, 1688877514451542⟩, ⟨false, 1497127975399815⟩, ⟨false, 1331940055616666⟩, ⟨false, 1188955264636304⟩, ⟨false, 1064628914903085⟩, ⟨false, 956061907636599⟩, ⟨false, 860870454611500⟩, ⟨false, 777084482734147⟩, ⟨false, 703067890661269⟩, ⟨false, 637455573994779⟩, ⟨false, 579088853181670⟩, ⟨false, 526998787753358⟩, ⟨false, 480409833836064⟩, ⟨false, 438624150450883⟩, ⟨false, 401048315500785⟩]⟩,
      some ⟨⟨3447, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7940388872915257⟩, ⟨false, 7750903081682892⟩, ⟨false, 7570185430497033⟩, ⟨false, 7397782779372978⟩, ⟨false, 7233267411443661⟩, ⟨false, 7076235538335897⟩, ⟨false, 6926305896071776⟩, ⟨false, 6783118425886897⟩, ⟨false, 6646333034711874⟩, ⟨false, 6515628430395458⟩, ⟨false, 6390701027058009⟩, ⟨false, 6271263916254498⟩, ⟨false, 6157045899897904⟩, ⟨false, 6047790581148193⟩, ⟨false, 5943255509709984⟩, ⟨false, 5843211378204740⟩, ⟨false, 5747441266491811⟩, ⟨false, 5655739931007838⟩, ⟨false, 5567913136376743⟩, ⟨false, 5483777026713648⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S22C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S22C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C1.hHi prawitzN20S22C1.c ⟨⟨false, 45153078661390582⟩, ⟨false, 45153078661390583⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C1.highPanels = []))))))
    prawitzN20S22C1_fin

theorem prawitzN20S22C1_ok :
    checkHCellSpec [20] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C1 = true :=
  checkHCellSpec_of_cons prawitzN20S22C1_20To39_ok

private theorem prawitzN20S22C2_jsq :
    cellJsquareDI ⟨301, 200⟩ prawitzN20S22C2.zetaLo = some ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨941, 8960⟩, [(⟨false, 6620637890862253⟩, ⟨false, 92351975135462656⟩), (⟨false, 6824248937683119⟩, ⟨false, 91483945519736730⟩), (⟨false, 7018807447528158⟩, ⟨false, 90632353196391564⟩), (⟨false, 7204657474319640⟩, ⟨false, 89796711153729721⟩), (⟨false, 7382128269633087⟩, ⟨false, 88976647744221044⟩), (⟨false, 7551527783967916⟩, ⟨false, 88171801638707079⟩), (⟨false, 7713159378214746⟩, ⟨false, 87381820904581289⟩), (⟨false, 7867315618608061⟩, ⟨false, 86606360594588950⟩), (⟨false, 8014278651810198⟩, ⟨false, 85845168400374441⟩), (⟨false, 8154328441883889⟩, ⟨false, 85097930460221943⟩), (⟨false, 8287728813902578⟩, ⟨false, 84364242643325918⟩), (⟨false, 8414726185227515⟩, ⟨false, 83643794988938409⟩), (⟨false, 8535564661628995⟩, ⟨false, 82936285459398060⟩), (⟨false, 8650479619400177⟩, ⟨false, 82241421839072669⟩), (⟨false, 8759698009502834⟩, ⟨false, 81558915281108164⟩), (⟨false, 8863438651265051⟩, ⟨false, 80888486226778061⟩), (⟨false, 8961912515986717⟩, ⟨false, 80229862229812435⟩), (⟨false, 9055323000796368⟩, ⟨false, 79582777747498664⟩), (⟨false, 9143866193091546⟩, ⟨false, 78946973953739699⟩), (⟨false, 9227731125883434⟩, ⟨false, 78322362266780719⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C2.lowPanels =
      [some ⟨⟨941, 8960⟩, ⟨7, 25⟩, [(⟨false, 16843028616901231⟩, ⟨false, 26050093916027766⟩), (⟨false, 16118590188218354⟩, ⟨false, 24263862538074459⟩), (⟨false, 15424202248760707⟩, ⟨false, 22629039072569395⟩), (⟨false, 14760151384476310⟩, ⟨false, 21129754036079044⟩), (⟨false, 14126181148445099⟩, ⟨false, 19752125855227963⟩), (⟨false, 13521653961922865⟩, ⟨false, 18483976575706286⟩), (⟨false, 12944095311659989⟩, ⟨false, 17314592203683295⟩), (⟨false, 12390686759948245⟩, ⟨false, 16234520198650642⟩), (⟨false, 11865575059247416⟩, ⟨false, 15235397950699247⟩), (⟨false, 11366953403475725⟩, ⟨false, 14309807150361275⟩), (⟨false, 10893157827435351⟩, ⟨false, 13451149839976687⟩), (⟨false, 10442653534340829⟩, ⟨false, 12653542658149977⟩), (⟨false, 10014022864259396⟩, ⟨false, 11911726382483870⟩), (⟨false, 9605954639529936⟩, ⟨false, 11220988364129647⟩), (⟨false, 9216168865186422⟩, ⟨false, 10577095850033327⟩), (⟨false, 8843675027780656⟩, ⟨false, 9976238520731881⟩), (⟨false, 8489063560922197⟩, ⟨false, 9414978845893710⟩), (⟨false, 8151180474239683⟩, ⟨false, 8890209086869277⟩), (⟨false, 7828982075547226⟩, ⟨false, 8399113963771568⟩), (⟨false, 7521520085254245⟩, ⟨false, 7939138160938243⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C2.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 720649294858840⟩, ⟨false, 560849916083882⟩, ⟨false, 437790153324005⟩, ⟨false, 342692198881993⟩, ⟨false, 268963612836060⟩, ⟨false, 211628831116495⟩, ⟨false, 166915478757463⟩, ⟨false, 131951353106752⟩, ⟨false, 104541090752381⟩, ⟨false, 83000603030712⟩, ⟨false, 66033667941914⟩, ⟨false, 52639477621745⟩, ⟨false, 42043050283459⟩, ⟨false, 33642623475574⟩, ⟨false, 26969724133987⟩, ⟨false, 21658747294284⟩, ⟨false, 17423698733788⟩, ⟨false, 14040357177469⟩, ⟨false, 11332552047842⟩, ⟨false, 9161577530530⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C2.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 9737400544874041⟩, ⟨false, 9325163586955079⟩, ⟨false, 8944460244921015⟩, ⟨false, 8592146651254299⟩, ⟨false, 8265458248746602⟩, ⟨false, 7962072893877571⟩, ⟨false, 7679651765575179⟩, ⟨false, 7416251203733174⟩, ⟨false, 7170140820121443⟩, ⟨false, 6939777538177779⟩, ⟨false, 6723875463623895⟩, ⟨false, 6521182735927963⟩, ⟨false, 6330525139352136⟩, ⟨false, 6150909949371130⟩, ⟨false, 5981444379200032⟩, ⟨false, 5821484252125564⟩, ⟨false, 5670863995941346⟩, ⟨false, 5528263861995783⟩, ⟨false, 5393208542955271⟩, ⟨false, 5265028488010647⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S22C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨941, 8960⟩, [(⟨false, 6620637890862253⟩, ⟨false, 92351975135462656⟩), (⟨false, 6824248937683119⟩, ⟨false, 91483945519736730⟩), (⟨false, 7018807447528158⟩, ⟨false, 90632353196391564⟩), (⟨false, 7204657474319640⟩, ⟨false, 89796711153729721⟩), (⟨false, 7382128269633087⟩, ⟨false, 88976647744221044⟩), (⟨false, 7551527783967916⟩, ⟨false, 88171801638707079⟩), (⟨false, 7713159378214746⟩, ⟨false, 87381820904581289⟩), (⟨false, 7867315618608061⟩, ⟨false, 86606360594588950⟩), (⟨false, 8014278651810198⟩, ⟨false, 85845168400374441⟩), (⟨false, 8154328441883889⟩, ⟨false, 85097930460221943⟩), (⟨false, 8287728813902578⟩, ⟨false, 84364242643325918⟩), (⟨false, 8414726185227515⟩, ⟨false, 83643794988938409⟩), (⟨false, 8535564661628995⟩, ⟨false, 82936285459398060⟩), (⟨false, 8650479619400177⟩, ⟨false, 82241421839072669⟩), (⟨false, 8759698009502834⟩, ⟨false, 81558915281108164⟩), (⟨false, 8863438651265051⟩, ⟨false, 80888486226778061⟩), (⟨false, 8961912515986717⟩, ⟨false, 80229862229812435⟩), (⟨false, 9055323000796368⟩, ⟨false, 79582777747498664⟩), (⟨false, 9143866193091546⟩, ⟨false, 78946973953739699⟩), (⟨false, 9227731125883434⟩, ⟨false, 78322362266780719⟩)]⟩,
      some ⟨⟨941, 8960⟩, ⟨7, 25⟩, [(⟨false, 16843028616901231⟩, ⟨false, 26050093916027766⟩), (⟨false, 16118590188218354⟩, ⟨false, 24263862538074459⟩), (⟨false, 15424202248760707⟩, ⟨false, 22629039072569395⟩), (⟨false, 14760151384476310⟩, ⟨false, 21129754036079044⟩), (⟨false, 14126181148445099⟩, ⟨false, 19752125855227963⟩), (⟨false, 13521653961922865⟩, ⟨false, 18483976575706286⟩), (⟨false, 12944095311659989⟩, ⟨false, 17314592203683295⟩), (⟨false, 12390686759948245⟩, ⟨false, 16234520198650642⟩), (⟨false, 11865575059247416⟩, ⟨false, 15235397950699247⟩), (⟨false, 11366953403475725⟩, ⟨false, 14309807150361275⟩), (⟨false, 10893157827435351⟩, ⟨false, 13451149839976687⟩), (⟨false, 10442653534340829⟩, ⟨false, 12653542658149977⟩), (⟨false, 10014022864259396⟩, ⟨false, 11911726382483870⟩), (⟨false, 9605954639529936⟩, ⟨false, 11220988364129647⟩), (⟨false, 9216168865186422⟩, ⟨false, 10577095850033327⟩), (⟨false, 8843675027780656⟩, ⟨false, 9976238520731881⟩), (⟨false, 8489063560922197⟩, ⟨false, 9414978845893710⟩), (⟨false, 8151180474239683⟩, ⟨false, 8890209086869277⟩), (⟨false, 7828982075547226⟩, ⟨false, 8399113963771568⟩), (⟨false, 7521520085254245⟩, ⟨false, 7939138160938243⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 720649294858840⟩, ⟨false, 560849916083882⟩, ⟨false, 437790153324005⟩, ⟨false, 342692198881993⟩, ⟨false, 268963612836060⟩, ⟨false, 211628831116495⟩, ⟨false, 166915478757463⟩, ⟨false, 131951353106752⟩, ⟨false, 104541090752381⟩, ⟨false, 83000603030712⟩, ⟨false, 66033667941914⟩, ⟨false, 52639477621745⟩, ⟨false, 42043050283459⟩, ⟨false, 33642623475574⟩, ⟨false, 26969724133987⟩, ⟨false, 21658747294284⟩, ⟨false, 17423698733788⟩, ⟨false, 14040357177469⟩, ⟨false, 11332552047842⟩, ⟨false, 9161577530530⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 9737400544874041⟩, ⟨false, 9325163586955079⟩, ⟨false, 8944460244921015⟩, ⟨false, 8592146651254299⟩, ⟨false, 8265458248746602⟩, ⟨false, 7962072893877571⟩, ⟨false, 7679651765575179⟩, ⟨false, 7416251203733174⟩, ⟨false, 7170140820121443⟩, ⟨false, 6939777538177779⟩, ⟨false, 6723875463623895⟩, ⟨false, 6521182735927963⟩, ⟨false, 6330525139352136⟩, ⟨false, 6150909949371130⟩, ⟨false, 5981444379200032⟩, ⟨false, 5821484252125564⟩, ⟨false, 5670863995941346⟩, ⟨false, 5528263861995783⟩, ⟨false, 5393208542955271⟩, ⟨false, 5265028488010647⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S22C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S22C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S22C2_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C2.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 0 prawitzN20S22C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val 1 prawitzN20S22C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S22C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ prawitzN20S22C2.hHi prawitzN20S22C2.c ⟨⟨false, 42878495032360678⟩, ⟨false, 42878495032360679⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S22C2.highPanels = []))))))
    prawitzN20S22C2_fin

theorem prawitzN20S22C2_ok :
    checkHCellSpec [20] ⟨291, 200⟩ ⟨301, 200⟩ ⟨849453, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S22C2 = true :=
  checkHCellSpec_of_cons prawitzN20S22C2_20To39_ok

theorem prawitzN20Strip22_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip22 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip22_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip22 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip22_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S22C0, prawitzN20S22C1, prawitzN20S22C2] at hcell
  cases hcell with
  | head => exact prawitzN20S22C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S22C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S22C2_20To39_ok
      | tail _ hcell =>
        nomatch hcell

theorem prawitzN20Strip22_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip22 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip22_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip22 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip22_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S22C0, prawitzN20S22C1, prawitzN20S22C2] at hcell
  cases hcell with
  | head => exact prawitzN20S22C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S22C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S22C2_ok
      | tail _ hcell =>
        nomatch hcell

private theorem prawitzN20S23C0_jsq :
    cellJsquareDI ⟨311, 200⟩ prawitzN20S23C0.zetaLo = some ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7513, 32000⟩, [(⟨false, 26746732226501874⟩, ⟨false, 116188266935779977⟩), (⟨false, 26419473989242098⟩, ⟨false, 113675918005865410⟩), (⟨false, 26085788855560077⟩, ⟨false, 111309614465048310⟩), (⟨false, 25749810689449634⟩, ⟨false, 109077143366190699⟩), (⟨false, 25414793545899112⟩, ⟨false, 106967386641090332⟩), (⟨false, 25083271304185417⟩, ⟨false, 104970171282312633⟩), (⟨false, 24757189958799320⟩, ⟨false, 103076512817001078⟩), (⟨false, 24438017120031579⟩, ⟨false, 101278320831098758⟩), (⟨false, 24126872934607620⟩, ⟨false, 99568292584415398⟩), (⟨false, 23824501997314695⟩, ⟨false, 97939823831503865⟩), (⟨false, 23531408094688678⟩, ⟨false, 96386938090638058⟩), (⟨false, 23247905521296477⟩, ⟨false, 94904215291928484⟩), (⟨false, 22974149221039566⟩, ⟨false, 93486731766066295⟩), (⟨false, 22710168851372815⟩, ⟨false, 92130007351481943⟩), (⟨false, 22455896615572947⟩, ⟨false, 90830144062668831⟩), (⟨false, 22211189937371525⟩, ⟨false, 89583469467811655⟩), (⟨false, 21975849872516173⟩, ⟨false, 88386352311235007⟩), (⟨false, 21749636001615733⟩, ⟨false, 87235670335732566⟩), (⟨false, 21532278423162891⟩, ⟨false, 86128559443458152⟩), (⟨false, 21323487360887475⟩, ⟨false, 85062392763248021⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C0.lowPanels =
      [some ⟨⟨7513, 32000⟩, ⟨13, 50⟩, [(⟨false, 1236110017432622⟩, ⟨false, 430964206528365⟩), (⟨false, 1079972697823480⟩, ⟨false, 354591745221654⟩), (⟨false, 942152566507281⟩, ⟨false, 291871708980783⟩), (⟨false, 820893516820859⟩, ⟨false, 240345920757614⟩), (⟨false, 714500792746147⟩, ⟨false, 198001377425474⟩), (⟨false, 621373385294139⟩, ⟨false, 163189265904590⟩), (⟨false, 540023065075647⟩, ⟨false, 134558761150257⟩), (⟨false, 469083772184567⟩, ⟨false, 111002901385059⟩), (⟨false, 407314184543376⟩, ⟨false, 91614331619517⟩), (⟨false, 353595588098918⟩, ⟨false, 75649111241201⟩), (⟨false, 304209636290264⟩, ⟨false, 62497111948930⟩), (⟨false, 256582808199729⟩, ⟨false, 51657802191399⟩), (⟨false, 216709940444123⟩, ⟨false, 42720434662498⟩), (⟨false, 183291512245926⟩, ⟨false, 35347833390776⟩), (⟨false, 155250201454896⟩, ⟨false, 29263123952954⟩), (⟨false, 131692387266409⟩, ⟨false, 24238870394617⟩), (⟨false, 111876379552774⟩, ⟨false, 20088180497923⟩), (⟨false, 95186193081112⟩, ⟨false, 16657421131203⟩), (⟨false, 81109893236445⟩, ⟨false, 13820250843432⟩), (⟨false, 69221711390365⟩, ⟨false, 11472730317235⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨223, 256⟩, [⟨false, 5625831020421417⟩, ⟨false, 5022752543519100⟩, ⟨false, 4503820737070050⟩, ⟨false, 4054285342565808⟩, ⟨false, 3662482086929886⟩, ⟨false, 3319099181552671⟩, ⟨false, 3016634466547242⟩, ⟨false, 2748990423149392⟩, ⟨false, 2511169577947948⟩, ⟨false, 2297198368215100⟩, ⟨false, 2099881746246115⟩, ⟨false, 1924258606728110⟩, ⟨false, 1766607207985961⟩, ⟨false, 1625180475002092⟩, ⟨false, 1498261775439270⟩, ⟨false, 1383971941879939⟩, ⟨false, 1280722382855451⟩, ⟨false, 1187164719192133⟩, ⟨false, 1102149830195933⟩, ⟨false, 1024694442953488⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C0.highPanels =
      [some ⟨⟨223, 256⟩, ⟨1023, 1024⟩, [⟨false, 6632322893538614⟩, ⟨false, 6529392658353770⟩, ⟨false, 6429995645124630⟩, ⟨false, 6333877528374167⟩, ⟨false, 6240926402859991⟩, ⟨false, 6151034432033898⟩, ⟨false, 6064097693213356⟩, ⟨false, 5980016028933872⟩, ⟨false, 5898692904221068⟩, ⟨false, 5820035269533042⟩, ⟨false, 5743953429134796⟩, ⟨false, 5670360914677104⟩, ⟨false, 5599174363762438⟩, ⟨false, 5530313403290109⟩, ⟨false, 5463700537382110⟩, ⟨false, 5399261039699822⟩, ⟨false, 5336922849970169⟩, ⟨false, 5276616474547760⟩, ⟨false, 5218274890847124⟩, ⟨false, 5161833455486443⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨7513, 32000⟩, [(⟨false, 26746732226501874⟩, ⟨false, 116188266935779977⟩), (⟨false, 26419473989242098⟩, ⟨false, 113675918005865410⟩), (⟨false, 26085788855560077⟩, ⟨false, 111309614465048310⟩), (⟨false, 25749810689449634⟩, ⟨false, 109077143366190699⟩), (⟨false, 25414793545899112⟩, ⟨false, 106967386641090332⟩), (⟨false, 25083271304185417⟩, ⟨false, 104970171282312633⟩), (⟨false, 24757189958799320⟩, ⟨false, 103076512817001078⟩), (⟨false, 24438017120031579⟩, ⟨false, 101278320831098758⟩), (⟨false, 24126872934607620⟩, ⟨false, 99568292584415398⟩), (⟨false, 23824501997314695⟩, ⟨false, 97939823831503865⟩), (⟨false, 23531408094688678⟩, ⟨false, 96386938090638058⟩), (⟨false, 23247905521296477⟩, ⟨false, 94904215291928484⟩), (⟨false, 22974149221039566⟩, ⟨false, 93486731766066295⟩), (⟨false, 22710168851372815⟩, ⟨false, 92130007351481943⟩), (⟨false, 22455896615572947⟩, ⟨false, 90830144062668831⟩), (⟨false, 22211189937371525⟩, ⟨false, 89583469467811655⟩), (⟨false, 21975849872516173⟩, ⟨false, 88386352311235007⟩), (⟨false, 21749636001615733⟩, ⟨false, 87235670335732566⟩), (⟨false, 21532278423162891⟩, ⟨false, 86128559443458152⟩), (⟨false, 21323487360887475⟩, ⟨false, 85062392763248021⟩)]⟩,
      some ⟨⟨7513, 32000⟩, ⟨13, 50⟩, [(⟨false, 1236110017432622⟩, ⟨false, 430964206528365⟩), (⟨false, 1079972697823480⟩, ⟨false, 354591745221654⟩), (⟨false, 942152566507281⟩, ⟨false, 291871708980783⟩), (⟨false, 820893516820859⟩, ⟨false, 240345920757614⟩), (⟨false, 714500792746147⟩, ⟨false, 198001377425474⟩), (⟨false, 621373385294139⟩, ⟨false, 163189265904590⟩), (⟨false, 540023065075647⟩, ⟨false, 134558761150257⟩), (⟨false, 469083772184567⟩, ⟨false, 111002901385059⟩), (⟨false, 407314184543376⟩, ⟨false, 91614331619517⟩), (⟨false, 353595588098918⟩, ⟨false, 75649111241201⟩), (⟨false, 304209636290264⟩, ⟨false, 62497111948930⟩), (⟨false, 256582808199729⟩, ⟨false, 51657802191399⟩), (⟨false, 216709940444123⟩, ⟨false, 42720434662498⟩), (⟨false, 183291512245926⟩, ⟨false, 35347833390776⟩), (⟨false, 155250201454896⟩, ⟨false, 29263123952954⟩), (⟨false, 131692387266409⟩, ⟨false, 24238870394617⟩), (⟨false, 111876379552774⟩, ⟨false, 20088180497923⟩), (⟨false, 95186193081112⟩, ⟨false, 16657421131203⟩), (⟨false, 81109893236445⟩, ⟨false, 13820250843432⟩), (⟨false, 69221711390365⟩, ⟨false, 11472730317235⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨223, 256⟩, [⟨false, 5625831020421417⟩, ⟨false, 5022752543519100⟩, ⟨false, 4503820737070050⟩, ⟨false, 4054285342565808⟩, ⟨false, 3662482086929886⟩, ⟨false, 3319099181552671⟩, ⟨false, 3016634466547242⟩, ⟨false, 2748990423149392⟩, ⟨false, 2511169577947948⟩, ⟨false, 2297198368215100⟩, ⟨false, 2099881746246115⟩, ⟨false, 1924258606728110⟩, ⟨false, 1766607207985961⟩, ⟨false, 1625180475002092⟩, ⟨false, 1498261775439270⟩, ⟨false, 1383971941879939⟩, ⟨false, 1280722382855451⟩, ⟨false, 1187164719192133⟩, ⟨false, 1102149830195933⟩, ⟨false, 1024694442953488⟩]⟩,
      some ⟨⟨223, 256⟩, ⟨1023, 1024⟩, [⟨false, 6632322893538614⟩, ⟨false, 6529392658353770⟩, ⟨false, 6429995645124630⟩, ⟨false, 6333877528374167⟩, ⟨false, 6240926402859991⟩, ⟨false, 6151034432033898⟩, ⟨false, 6064097693213356⟩, ⟨false, 5980016028933872⟩, ⟨false, 5898692904221068⟩, ⟨false, 5820035269533042⟩, ⟨false, 5743953429134796⟩, ⟨false, 5670360914677104⟩, ⟨false, 5599174363762438⟩, ⟨false, 5530313403290109⟩, ⟨false, 5463700537382110⟩, ⟨false, 5399261039699822⟩, ⟨false, 5336922849970169⟩, ⟨false, 5276616474547760⟩, ⟨false, 5218274890847124⟩, ⟨false, 5161833455486443⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S23C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S23C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S23C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S23C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S23C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S23C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S23C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C0.hHi prawitzN20S23C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S23C0.highPanels = []))))))
    prawitzN20S23C0_fin

theorem prawitzN20S23C0_ok :
    checkHCellSpec [20] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C0 = true :=
  checkHCellSpec_of_cons prawitzN20S23C0_20To39_ok

private theorem prawitzN20S23C1_jsq :
    cellJsquareDI ⟨311, 200⟩ prawitzN20S23C1.zetaLo = some ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨697, 5600⟩, [(⟨false, 9735701974814694⟩, ⟨false, 102609884479564708⟩), (⟨false, 9984222662604592⟩, ⟨false, 101426787890205810⟩), (⟨false, 10217473463402352⟩, ⟨false, 100271960283440224⟩), (⟨false, 10436209690724373⟩, ⟨false, 99144699071300812⟩), (⟨false, 10641151829054673⟩, ⟨false, 98044049716666014⟩), (⟨false, 10832999604838416⟩, ⟨false, 96969211416434625⟩), (⟨false, 11012396419247077⟩, ⟨false, 95919416376956418⟩), (⟨false, 11179966155857453⟩, ⟨false, 94893923781737013⟩), (⟨false, 11336303460558464⟩, ⟨false, 93892015404338221⟩), (⟨false, 11481975075602799⟩, ⟨false, 92912996950834200⟩), (⟨false, 11617521113618738⟩, ⟨false, 91956302846161712⟩), (⟨false, 11743466797341585⟩, ⟨false, 91021241050687719⟩), (⟨false, 11860298718471870⟩, ⟨false, 90107129940858835⟩), (⟨false, 11968480046627388⟩, ⟨false, 89213362630396214⟩), (⟨false, 12068456126081863⟩, ⟨false, 88339352122858184⟩), (⟨false, 12160651229943655⟩, ⟨false, 87484532335550666⟩), (⟨false, 12245469526190314⟩, ⟨false, 86648352591498651⟩), (⟨false, 12323296000101428⟩, ⟨false, 85830281202001542⟩), (⟨false, 12394497335039625⟩, ⟨false, 85029803982345076⟩), (⟨false, 12459422753442810⟩, ⟨false, 84246423386844404⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C1.lowPanels =
      [some ⟨⟨697, 5600⟩, ⟨7, 25⟩, [(⟨false, 15934397175831951⟩, ⟨false, 19384414639048647⟩), (⟨false, 15152730402580919⟩, ⟨false, 17852274804822509⟩), (⟨false, 14403124171477030⟩, ⟨false, 16461135705798425⟩), (⟨false, 13686440235073033⟩, ⟨false, 15195803640463918⟩), (⟨false, 13002855312979863⟩, ⟨false, 14042970494528837⟩), (⟨false, 12352043107359235⟩, ⟨false, 12990951926417287⟩), (⟨false, 11733315098484357⟩, ⟨false, 12029465060367939⟩), (⟨false, 11144249992071707⟩, ⟨false, 11149439355776104⟩), (⟨false, 10580837588751932⟩, ⟨false, 10342855381370838⟩), (⟨false, 10048433969968504⟩, ⟨false, 9602607099504839⟩), (⟨false, 9545142528268417⟩, ⟨false, 8922383991715460⟩), (⟨false, 9069195919497316⟩, ⟨false, 8296569958400330⟩), (⟨false, 8618946214653754⟩, ⟨false, 7720156424763305⟩), (⟨false, 8192855968291700⟩, ⟨false, 7188667500033287⟩), (⟨false, 7789490074887726⟩, ⟨false, 6698095382048136⟩), (⟨false, 7405982185274515⟩, ⟨false, 6244844486718153⟩), (⟨false, 7041606722282622⟩, ⟨false, 5825683021583137⟩), (⟨false, 6697033275093417⟩, ⟨false, 5437700922842021⟩), (⟨false, 6370961541488100⟩, ⟨false, 5078273242612078⟩), (⟨false, 6062206584258643⟩, ⟨false, 4745028213330510⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C1.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3327, 4096⟩, [⟨false, 1888916238138248⟩, ⟨false, 1562418057012818⟩, ⟨false, 1297948052620600⟩, ⟨false, 1082632298277948⟩, ⟨false, 906493984244236⟩, ⟨false, 761752096825113⟩, ⟨false, 642301269661482⟩, ⟨false, 543323272253617⟩, ⟨false, 460994813808442⟩, ⟨false, 392266309586970⟩, ⟨false, 334693290619666⟩, ⟨false, 286307130654878⟩, ⟨false, 245515330887193⟩, ⟨false, 211024167191870⟩, ⟨false, 181778360040381⟩, ⟨false, 156913778659968⟩, ⟨false, 135720181680670⟩, ⟨false, 117611727451673⟩, ⟨false, 102103529924826⟩, ⟨false, 88792941458692⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C1.highPanels =
      [some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7939075722608224⟩, ⟨false, 7648484208023872⟩, ⟨false, 7375263786883614⟩, ⟨false, 7117883163742483⟩, ⟨false, 6875231772354899⟩, ⟨false, 6646285701363415⟩, ⟨false, 6430100490604474⟩, ⟨false, 6225804550403267⟩, ⟨false, 6032593148574433⟩, ⟨false, 5849722914838242⟩, ⟨false, 5676506816897923⟩, ⟨false, 5512309566545377⟩, ⟨false, 5356543417907825⟩, ⟨false, 5209494227643790⟩, ⟨false, 5070008326794713⟩, ⟨false, 4937486563376400⟩, ⟨false, 4811495395400767⟩, ⟨false, 4691632615016183⟩, ⟨false, 4577524873669133⟩, ⟨false, 4468825414014767⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S23C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨697, 5600⟩, [(⟨false, 9735701974814694⟩, ⟨false, 102609884479564708⟩), (⟨false, 9984222662604592⟩, ⟨false, 101426787890205810⟩), (⟨false, 10217473463402352⟩, ⟨false, 100271960283440224⟩), (⟨false, 10436209690724373⟩, ⟨false, 99144699071300812⟩), (⟨false, 10641151829054673⟩, ⟨false, 98044049716666014⟩), (⟨false, 10832999604838416⟩, ⟨false, 96969211416434625⟩), (⟨false, 11012396419247077⟩, ⟨false, 95919416376956418⟩), (⟨false, 11179966155857453⟩, ⟨false, 94893923781737013⟩), (⟨false, 11336303460558464⟩, ⟨false, 93892015404338221⟩), (⟨false, 11481975075602799⟩, ⟨false, 92912996950834200⟩), (⟨false, 11617521113618738⟩, ⟨false, 91956302846161712⟩), (⟨false, 11743466797341585⟩, ⟨false, 91021241050687719⟩), (⟨false, 11860298718471870⟩, ⟨false, 90107129940858835⟩), (⟨false, 11968480046627388⟩, ⟨false, 89213362630396214⟩), (⟨false, 12068456126081863⟩, ⟨false, 88339352122858184⟩), (⟨false, 12160651229943655⟩, ⟨false, 87484532335550666⟩), (⟨false, 12245469526190314⟩, ⟨false, 86648352591498651⟩), (⟨false, 12323296000101428⟩, ⟨false, 85830281202001542⟩), (⟨false, 12394497335039625⟩, ⟨false, 85029803982345076⟩), (⟨false, 12459422753442810⟩, ⟨false, 84246423386844404⟩)]⟩,
      some ⟨⟨697, 5600⟩, ⟨7, 25⟩, [(⟨false, 15934397175831951⟩, ⟨false, 19384414639048647⟩), (⟨false, 15152730402580919⟩, ⟨false, 17852274804822509⟩), (⟨false, 14403124171477030⟩, ⟨false, 16461135705798425⟩), (⟨false, 13686440235073033⟩, ⟨false, 15195803640463918⟩), (⟨false, 13002855312979863⟩, ⟨false, 14042970494528837⟩), (⟨false, 12352043107359235⟩, ⟨false, 12990951926417287⟩), (⟨false, 11733315098484357⟩, ⟨false, 12029465060367939⟩), (⟨false, 11144249992071707⟩, ⟨false, 11149439355776104⟩), (⟨false, 10580837588751932⟩, ⟨false, 10342855381370838⟩), (⟨false, 10048433969968504⟩, ⟨false, 9602607099504839⟩), (⟨false, 9545142528268417⟩, ⟨false, 8922383991715460⟩), (⟨false, 9069195919497316⟩, ⟨false, 8296569958400330⟩), (⟨false, 8618946214653754⟩, ⟨false, 7720156424763305⟩), (⟨false, 8192855968291700⟩, ⟨false, 7188667500033287⟩), (⟨false, 7789490074887726⟩, ⟨false, 6698095382048136⟩), (⟨false, 7405982185274515⟩, ⟨false, 6244844486718153⟩), (⟨false, 7041606722282622⟩, ⟨false, 5825683021583137⟩), (⟨false, 6697033275093417⟩, ⟨false, 5437700922842021⟩), (⟨false, 6370961541488100⟩, ⟨false, 5078273242612078⟩), (⟨false, 6062206584258643⟩, ⟨false, 4745028213330510⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3327, 4096⟩, [⟨false, 1888916238138248⟩, ⟨false, 1562418057012818⟩, ⟨false, 1297948052620600⟩, ⟨false, 1082632298277948⟩, ⟨false, 906493984244236⟩, ⟨false, 761752096825113⟩, ⟨false, 642301269661482⟩, ⟨false, 543323272253617⟩, ⟨false, 460994813808442⟩, ⟨false, 392266309586970⟩, ⟨false, 334693290619666⟩, ⟨false, 286307130654878⟩, ⟨false, 245515330887193⟩, ⟨false, 211024167191870⟩, ⟨false, 181778360040381⟩, ⟨false, 156913778659968⟩, ⟨false, 135720181680670⟩, ⟨false, 117611727451673⟩, ⟨false, 102103529924826⟩, ⟨false, 88792941458692⟩]⟩,
      some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 7939075722608224⟩, ⟨false, 7648484208023872⟩, ⟨false, 7375263786883614⟩, ⟨false, 7117883163742483⟩, ⟨false, 6875231772354899⟩, ⟨false, 6646285701363415⟩, ⟨false, 6430100490604474⟩, ⟨false, 6225804550403267⟩, ⟨false, 6032593148574433⟩, ⟨false, 5849722914838242⟩, ⟨false, 5676506816897923⟩, ⟨false, 5512309566545377⟩, ⟨false, 5356543417907825⟩, ⟨false, 5209494227643790⟩, ⟨false, 5070008326794713⟩, ⟨false, 4937486563376400⟩, ⟨false, 4811495395400767⟩, ⟨false, 4691632615016183⟩, ⟨false, 4577524873669133⟩, ⟨false, 4468825414014767⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S23C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S23C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S23C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S23C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S23C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 0 prawitzN20S23C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S23C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val 1 prawitzN20S23C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S23C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ prawitzN20S23C1.hHi prawitzN20S23C1.c ⟨⟨false, 50439723536313095⟩, ⟨false, 50439723536313096⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S23C1.highPanels = []))))))
    prawitzN20S23C1_fin

theorem prawitzN20S23C1_ok :
    checkHCellSpec [20] ⟨301, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S23C1 = true :=
  checkHCellSpec_of_cons prawitzN20S23C1_20To39_ok

theorem prawitzN20Strip23_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip23 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip23_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip23 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip23_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S23C0, prawitzN20S23C1] at hcell
  cases hcell with
  | head => exact prawitzN20S23C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S23C1_20To39_ok
    | tail _ hcell =>
      nomatch hcell

theorem prawitzN20Strip23_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip23 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip23_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip23 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip23_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S23C0, prawitzN20S23C1] at hcell
  cases hcell with
  | head => exact prawitzN20S23C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S23C1_ok
    | tail _ hcell =>
      nomatch hcell

private theorem prawitzN20S24C0_jsq :
    cellJsquareDI ⟨321, 200⟩ prawitzN20S24C0.zetaLo = some ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S24C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 0 prawitzN20S24C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨10281, 89600⟩, [(⟨false, 8671137739633010⟩, ⟨false, 99025640833001268⟩), (⟨false, 8925947043365742⟩, ⟨false, 98038113743980658⟩), (⟨false, 9168375040240667⟩, ⟨false, 97070500533322196⟩), (⟨false, 9398920972491122⟩, ⟨false, 96122333336356928⟩), (⟨false, 9618065336179893⟩, ⟨false, 95193212761921464⟩), (⟨false, 9826274191494735⟩, ⟨false, 94282554121331953⟩), (⟨false, 10023999225231956⟩, ⟨false, 93389897211681496⟩), (⟨false, 10211659201481747⟩, ⟨false, 92514794615488713⟩), (⟨false, 10389665146139758⟩, ⟨false, 91656812891991097⟩), (⟨false, 10558412277199108⟩, ⟨false, 90815527929017650⟩), (⟨false, 10718280597727570⟩, ⟨false, 89990528099937901⟩), (⟨false, 10869635466894632⟩, ⟨false, 89181517795873556⟩), (⟨false, 11012839683494909⟩, ⟨false, 88388060748394217⟩), (⟨false, 11148225731401578⟩, ⟨false, 87609728596764023⟩), (⟨false, 11276114485863159⟩, ⟨false, 86846153225549345⟩), (⟨false, 11396818146218281⟩, ⟨false, 86096976591319099⟩), (⟨false, 11510636820303836⟩, ⟨false, 85361851814034045⟩), (⟨false, 11617858979684378⟩, ⟨false, 84640439327686269⟩), (⟨false, 11718761897992239⟩, ⟨false, 83932409045436136⟩), (⟨false, 11813612072999412⟩, ⟨false, 83237440350978806⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S24C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 1 prawitzN20S24C0.lowPanels =
      [some ⟨⟨10281, 89600⟩, ⟨7, 25⟩, [(⟨false, 19413547634335796⟩, ⟨false, 24827727688069582⟩), (⟨false, 18594417557002426⟩, ⟨false, 23069513562050102⟩), (⟨false, 17802438317844145⟩, ⟨false, 21461279707614981⟩), (⟨false, 17039376864494928⟩, ⟨false, 19987620473137297⟩), (⟨false, 16306178943487332⟩, ⟨false, 18634982431589680⟩), (⟨false, 15603170127411086⟩, ⟨false, 17391413621317207⟩), (⟨false, 14927753897072309⟩, ⟨false, 16246349733979221⟩), (⟨false, 14275117177871857⟩, ⟨false, 15190431470373419⟩), (⟨false, 13654701973824212⟩, ⟨false, 14215348228445770⟩), (⟨false, 13064708267175463⟩, ⟨false, 13313704072397604⟩), (⟨false, 12503443472789407⟩, ⟨false, 12478902584853419⟩), (⟨false, 11969316330892818⟩, ⟨false, 11705047748157914⟩), (⟨false, 11460831103570488⟩, ⟨false, 10986858454677948⟩), (⟨false, 10976582044369702⟩, ⟨false, 10319594624887131⟩), (⟨false, 10510914929435174⟩, ⟨false, 9698993228723114⟩), (⟨false, 10067579464764082⟩, ⟨false, 9121212770739175⟩), (⟨false, 9645983542589074⟩, ⟨false, 8582785021616726⟩), (⟨false, 9244735537590680⟩, ⟨false, 8080572964860080⟩), (⟨false, 8862572489951123⟩, ⟨false, 7611734083921892⟩), (⟨false, 8498343508367785⟩, ⟨false, 7173688246550798⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S24C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 0 prawitzN20S24C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨6399, 8192⟩, [⟨false, 1672976662446691⟩, ⟨false, 1354438008539830⟩, ⟨false, 1100471734392757⟩, ⟨false, 897151154215824⟩, ⟨false, 733739362825102⟩, ⟨false, 601915798691625⟩, ⟨false, 495200435719594⟩, ⟨false, 408522702314538⟩, ⟨false, 337896961251121⟩, ⟨false, 280176877363986⟩, ⟨false, 232868505885775⟩, ⟨false, 193987327586063⟩, ⟨false, 161948350658684⟩, ⟨false, 135481224234999⟩, ⟨false, 113564368141926⟩, ⟨false, 95373633002301⟩, ⟨false, 80242116701511⟩, ⟨false, 67628586569085⟩, ⟨false, 57092569410622⟩, ⟨false, 48274629955723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S24C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 1 prawitzN20S24C0.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9106176502391902⟩, ⟨false, 8737505180693975⟩, ⟨false, 8394461790699516⟩, ⟨false, 8074690487040132⟩, ⟨false, 7775814988598292⟩, ⟨false, 7496132856564001⟩, ⟨false, 7234099012554863⟩, ⟨false, 6988310039940658⟩, ⟨false, 6757490129914712⟩, ⟨false, 6540478494257199⟩, ⟨false, 6336218086451156⟩, ⟨false, 6143745490309227⟩, ⟨false, 5962181850800770⟩, ⟨false, 5790724735558308⟩, ⟨false, 5628640827787333⟩, ⟨false, 5475631240159407⟩, ⟨false, 5331252024384283⟩, ⟨false, 5194439943042191⟩, ⟨false, 5064678271944109⟩, ⟨false, 4941492577739322⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S24C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ ⟨321, 200⟩ ⟨41177, 50000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S24C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨10281, 89600⟩, [(⟨false, 8671137739633010⟩, ⟨false, 99025640833001268⟩), (⟨false, 8925947043365742⟩, ⟨false, 98038113743980658⟩), (⟨false, 9168375040240667⟩, ⟨false, 97070500533322196⟩), (⟨false, 9398920972491122⟩, ⟨false, 96122333336356928⟩), (⟨false, 9618065336179893⟩, ⟨false, 95193212761921464⟩), (⟨false, 9826274191494735⟩, ⟨false, 94282554121331953⟩), (⟨false, 10023999225231956⟩, ⟨false, 93389897211681496⟩), (⟨false, 10211659201481747⟩, ⟨false, 92514794615488713⟩), (⟨false, 10389665146139758⟩, ⟨false, 91656812891991097⟩), (⟨false, 10558412277199108⟩, ⟨false, 90815527929017650⟩), (⟨false, 10718280597727570⟩, ⟨false, 89990528099937901⟩), (⟨false, 10869635466894632⟩, ⟨false, 89181517795873556⟩), (⟨false, 11012839683494909⟩, ⟨false, 88388060748394217⟩), (⟨false, 11148225731401578⟩, ⟨false, 87609728596764023⟩), (⟨false, 11276114485863159⟩, ⟨false, 86846153225549345⟩), (⟨false, 11396818146218281⟩, ⟨false, 86096976591319099⟩), (⟨false, 11510636820303836⟩, ⟨false, 85361851814034045⟩), (⟨false, 11617858979684378⟩, ⟨false, 84640439327686269⟩), (⟨false, 11718761897992239⟩, ⟨false, 83932409045436136⟩), (⟨false, 11813612072999412⟩, ⟨false, 83237440350978806⟩)]⟩,
      some ⟨⟨10281, 89600⟩, ⟨7, 25⟩, [(⟨false, 19413547634335796⟩, ⟨false, 24827727688069582⟩), (⟨false, 18594417557002426⟩, ⟨false, 23069513562050102⟩), (⟨false, 17802438317844145⟩, ⟨false, 21461279707614981⟩), (⟨false, 17039376864494928⟩, ⟨false, 19987620473137297⟩), (⟨false, 16306178943487332⟩, ⟨false, 18634982431589680⟩), (⟨false, 15603170127411086⟩, ⟨false, 17391413621317207⟩), (⟨false, 14927753897072309⟩, ⟨false, 16246349733979221⟩), (⟨false, 14275117177871857⟩, ⟨false, 15190431470373419⟩), (⟨false, 13654701973824212⟩, ⟨false, 14215348228445770⟩), (⟨false, 13064708267175463⟩, ⟨false, 13313704072397604⟩), (⟨false, 12503443472789407⟩, ⟨false, 12478902584853419⟩), (⟨false, 11969316330892818⟩, ⟨false, 11705047748157914⟩), (⟨false, 11460831103570488⟩, ⟨false, 10986858454677948⟩), (⟨false, 10976582044369702⟩, ⟨false, 10319594624887131⟩), (⟨false, 10510914929435174⟩, ⟨false, 9698993228723114⟩), (⟨false, 10067579464764082⟩, ⟨false, 9121212770739175⟩), (⟨false, 9645983542589074⟩, ⟨false, 8582785021616726⟩), (⟨false, 9244735537590680⟩, ⟨false, 8080572964860080⟩), (⟨false, 8862572489951123⟩, ⟨false, 7611734083921892⟩), (⟨false, 8498343508367785⟩, ⟨false, 7173688246550798⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨6399, 8192⟩, [⟨false, 1672976662446691⟩, ⟨false, 1354438008539830⟩, ⟨false, 1100471734392757⟩, ⟨false, 897151154215824⟩, ⟨false, 733739362825102⟩, ⟨false, 601915798691625⟩, ⟨false, 495200435719594⟩, ⟨false, 408522702314538⟩, ⟨false, 337896961251121⟩, ⟨false, 280176877363986⟩, ⟨false, 232868505885775⟩, ⟨false, 193987327586063⟩, ⟨false, 161948350658684⟩, ⟨false, 135481224234999⟩, ⟨false, 113564368141926⟩, ⟨false, 95373633002301⟩, ⟨false, 80242116701511⟩, ⟨false, 67628586569085⟩, ⟨false, 57092569410622⟩, ⟨false, 48274629955723⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9106176502391902⟩, ⟨false, 8737505180693975⟩, ⟨false, 8394461790699516⟩, ⟨false, 8074690487040132⟩, ⟨false, 7775814988598292⟩, ⟨false, 7496132856564001⟩, ⟨false, 7234099012554863⟩, ⟨false, 6988310039940658⟩, ⟨false, 6757490129914712⟩, ⟨false, 6540478494257199⟩, ⟨false, 6336218086451156⟩, ⟨false, 6143745490309227⟩, ⟨false, 5962181850800770⟩, ⟨false, 5790724735558308⟩, ⟨false, 5628640827787333⟩, ⟨false, 5475631240159407⟩, ⟨false, 5331252024384283⟩, ⟨false, 5194439943042191⟩, ⟨false, 5064678271944109⟩, ⟨false, 4941492577739322⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S24C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨311, 200⟩ ⟨321, 200⟩ ⟨41177, 50000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S24C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S24C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 0 prawitzN20S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S24C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 1 prawitzN20S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S24C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S24C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 0 prawitzN20S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S24C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val 1 prawitzN20S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S24C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ prawitzN20S24C0.hHi prawitzN20S24C0.c ⟨⟨false, 60778398615803789⟩, ⟨false, 60778398615803790⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S24C0.highPanels = []))))))
    prawitzN20S24C0_fin

theorem prawitzN20S24C0_ok :
    checkHCellSpec [20] ⟨311, 200⟩ ⟨321, 200⟩ ⟨41177, 50000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S24C0 = true :=
  checkHCellSpec_of_cons prawitzN20S24C0_20To39_ok

theorem prawitzN20Strip24_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip24 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip24_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip24 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip24_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S24C0] at hcell
  cases hcell with
  | head => exact prawitzN20S24C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip24_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip24 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip24_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip24 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip24_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S24C0] at hcell
  cases hcell with
  | head => exact prawitzN20S24C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S25C0_jsq :
    cellJsquareDI ⟨331, 200⟩ prawitzN20S25C0.zetaLo = some ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S25C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN20S25C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨10081, 64000⟩, [(⟨false, 17133137160563453⟩, ⟨false, 114030705391204314⟩), (⟨false, 17390503936363758⟩, ⟨false, 112287404029651043⟩), (⟨false, 17618143524361333⟩, ⟨false, 110603430395260554⟩), (⟨false, 17818382988308397⟩, ⟨false, 108976594038535056⟩), (⟨false, 17993382257643276⟩, ⟨false, 107404006377033491⟩), (⟨false, 18145145748997945⟩, ⟨false, 105883302974367699⟩), (⟨false, 18275533192663377⟩, ⟨false, 104412236682955783⟩), (⟨false, 18386275803968120⟩, ⟨false, 102988676766216775⟩), (⟨false, 18479023669131844⟩, ⟨false, 101610589437381021⟩), (⟨false, 18555212218171324⟩, ⟨false, 100276040948188660⟩), (⟨false, 18616216862525027⟩, ⟨false, 98983194031282735⟩), (⟨false, 18663312282809852⟩, ⟨false, 97730300687061569⟩), (⟨false, 18697679497729230⟩, ⟨false, 96515697480484505⟩), (⟨false, 18720412446779371⟩, ⟨false, 95337801098703937⟩), (⟨false, 18732524119808727⟩, ⟨false, 94195104154550220⟩), (⟨false, 18734952264255682⟩, ⟨false, 93086171221776791⟩), (⟨false, 18728564698808988⟩, ⟨false, 92009660029526928⟩), (⟨false, 18714164730825061⟩, ⟨false, 90964271594658656⟩), (⟨false, 18692498398985637⟩, ⟨false, 89948738113059695⟩), (⟨false, 18664248611966161⟩, ⟨false, 88961876478091527⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S25C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN20S25C0.lowPanels =
      [some ⟨⟨10081, 64000⟩, ⟨7, 25⟩, [(⟨false, 12924765506679586⟩, ⟨false, 9834905288324555⟩), (⟨false, 12082509880222678⟩, ⟨false, 8832869836306595⟩), (⟨false, 11284930059697250⟩, ⟨false, 7941415357398951⟩), (⟨false, 10532195076246425⟩, ⟨false, 7147256956814387⟩), (⟨false, 9823742754766905⟩, ⟨false, 6438844073972907⟩), (⟨false, 9158481667805062⟩, ⟨false, 5806116451133457⟩), (⟨false, 8531767521603417⟩, ⟨false, 5240296669845206⟩), (⟨false, 7931242707156438⟩, ⟨false, 4733713493311063⟩), (⟨false, 7374588693445985⟩, ⟨false, 4279651196544338⟩), (⟨false, 6858379121526116⟩, ⟨false, 3872220850782373⟩), (⟨false, 6379493978846195⟩, ⟨false, 3506250181455917⟩), (⟨false, 5935085103587000⟩, ⟨false, 3177189162742704⟩), (⟨false, 5522546746373391⟩, ⟨false, 2881028965040135⟩), (⟨false, 5139490296065521⟩, ⟨false, 2614232249999999⟩), (⟨false, 4782320252342538⟩, ⟨false, 2373673123819447⟩), (⟨false, 4448242475665107⟩, ⟨false, 2156585323810711⟩), (⟨false, 4138691600406634⟩, ⟨false, 1960517434590156⟩), (⟨false, 3851700349608685⟩, ⟨false, 1783294115748177⟩), (⟨false, 3585485705210465⟩, ⟨false, 1622982478559937⟩), (⟨false, 3338427514413213⟩, ⟨false, 1477862880126441⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S25C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN20S25C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3193, 4096⟩, [⟨false, 2374519791282063⟩, ⟨false, 1967730692051409⟩, ⟨false, 1637817829381398⟩, ⟨false, 1368907000255981⟩, ⟨false, 1148658735437644⟩, ⟨false, 967430149807774⟩, ⟨false, 817646186806766⟩, ⟨false, 693325630631155⟩, ⟨false, 589722026393360⟩, ⟨false, 503050306613201⟩, ⟨false, 430277641904289⟩, ⟨false, 368962645070611⟩, ⟨false, 317131152171083⟩, ⟨false, 273179803270898⟩, ⟨false, 235800851417001⟩, ⟨false, 203923257455315⟩, ⟨false, 176666336562539⟩, ⟨false, 153303122381663⟩, ⟨false, 133231287999417⟩, ⟨false, 115949968994003⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S25C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN20S25C0.highPanels =
      [some ⟨⟨3193, 4096⟩, ⟨1023, 1024⟩, [⟨false, 11643088085604239⟩, ⟨false, 11270529765266853⟩, ⟨false, 10920625122783931⟩, ⟨false, 10591707408939205⟩, ⟨false, 10282893331693092⟩, ⟨false, 9992760120683996⟩, ⟨false, 9719470021594345⟩, ⟨false, 9461834032227057⟩, ⟨false, 9218758195981569⟩, ⟨false, 8989235414833148⟩, ⟨false, 8772338001843490⟩, ⟨false, 8567210904268464⟩, ⟨false, 8373065534893699⟩, ⟨false, 8189174155158988⟩, ⟨false, 8014864758989838⟩, ⟨false, 7849516411095457⟩, ⟨false, 7692554997866708⟩, ⟨false, 7543449352961321⟩, ⟨false, 7401707723237258⟩, ⟨false, 7266874543925977⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S25C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ ⟨331, 200⟩ ⟨405511, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S25C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨10081, 64000⟩, [(⟨false, 17133137160563453⟩, ⟨false, 114030705391204314⟩), (⟨false, 17390503936363758⟩, ⟨false, 112287404029651043⟩), (⟨false, 17618143524361333⟩, ⟨false, 110603430395260554⟩), (⟨false, 17818382988308397⟩, ⟨false, 108976594038535056⟩), (⟨false, 17993382257643276⟩, ⟨false, 107404006377033491⟩), (⟨false, 18145145748997945⟩, ⟨false, 105883302974367699⟩), (⟨false, 18275533192663377⟩, ⟨false, 104412236682955783⟩), (⟨false, 18386275803968120⟩, ⟨false, 102988676766216775⟩), (⟨false, 18479023669131844⟩, ⟨false, 101610589437381021⟩), (⟨false, 18555212218171324⟩, ⟨false, 100276040948188660⟩), (⟨false, 18616216862525027⟩, ⟨false, 98983194031282735⟩), (⟨false, 18663312282809852⟩, ⟨false, 97730300687061569⟩), (⟨false, 18697679497729230⟩, ⟨false, 96515697480484505⟩), (⟨false, 18720412446779371⟩, ⟨false, 95337801098703937⟩), (⟨false, 18732524119808727⟩, ⟨false, 94195104154550220⟩), (⟨false, 18734952264255682⟩, ⟨false, 93086171221776791⟩), (⟨false, 18728564698808988⟩, ⟨false, 92009660029526928⟩), (⟨false, 18714164730825061⟩, ⟨false, 90964271594658656⟩), (⟨false, 18692498398985637⟩, ⟨false, 89948738113059695⟩), (⟨false, 18664248611966161⟩, ⟨false, 88961876478091527⟩)]⟩,
      some ⟨⟨10081, 64000⟩, ⟨7, 25⟩, [(⟨false, 12924765506679586⟩, ⟨false, 9834905288324555⟩), (⟨false, 12082509880222678⟩, ⟨false, 8832869836306595⟩), (⟨false, 11284930059697250⟩, ⟨false, 7941415357398951⟩), (⟨false, 10532195076246425⟩, ⟨false, 7147256956814387⟩), (⟨false, 9823742754766905⟩, ⟨false, 6438844073972907⟩), (⟨false, 9158481667805062⟩, ⟨false, 5806116451133457⟩), (⟨false, 8531767521603417⟩, ⟨false, 5240296669845206⟩), (⟨false, 7931242707156438⟩, ⟨false, 4733713493311063⟩), (⟨false, 7374588693445985⟩, ⟨false, 4279651196544338⟩), (⟨false, 6858379121526116⟩, ⟨false, 3872220850782373⟩), (⟨false, 6379493978846195⟩, ⟨false, 3506250181455917⟩), (⟨false, 5935085103587000⟩, ⟨false, 3177189162742704⟩), (⟨false, 5522546746373391⟩, ⟨false, 2881028965040135⟩), (⟨false, 5139490296065521⟩, ⟨false, 2614232249999999⟩), (⟨false, 4782320252342538⟩, ⟨false, 2373673123819447⟩), (⟨false, 4448242475665107⟩, ⟨false, 2156585323810711⟩), (⟨false, 4138691600406634⟩, ⟨false, 1960517434590156⟩), (⟨false, 3851700349608685⟩, ⟨false, 1783294115748177⟩), (⟨false, 3585485705210465⟩, ⟨false, 1622982478559937⟩), (⟨false, 3338427514413213⟩, ⟨false, 1477862880126441⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3193, 4096⟩, [⟨false, 2374519791282063⟩, ⟨false, 1967730692051409⟩, ⟨false, 1637817829381398⟩, ⟨false, 1368907000255981⟩, ⟨false, 1148658735437644⟩, ⟨false, 967430149807774⟩, ⟨false, 817646186806766⟩, ⟨false, 693325630631155⟩, ⟨false, 589722026393360⟩, ⟨false, 503050306613201⟩, ⟨false, 430277641904289⟩, ⟨false, 368962645070611⟩, ⟨false, 317131152171083⟩, ⟨false, 273179803270898⟩, ⟨false, 235800851417001⟩, ⟨false, 203923257455315⟩, ⟨false, 176666336562539⟩, ⟨false, 153303122381663⟩, ⟨false, 133231287999417⟩, ⟨false, 115949968994003⟩]⟩,
      some ⟨⟨3193, 4096⟩, ⟨1023, 1024⟩, [⟨false, 11643088085604239⟩, ⟨false, 11270529765266853⟩, ⟨false, 10920625122783931⟩, ⟨false, 10591707408939205⟩, ⟨false, 10282893331693092⟩, ⟨false, 9992760120683996⟩, ⟨false, 9719470021594345⟩, ⟨false, 9461834032227057⟩, ⟨false, 9218758195981569⟩, ⟨false, 8989235414833148⟩, ⟨false, 8772338001843490⟩, ⟨false, 8567210904268464⟩, ⟨false, 8373065534893699⟩, ⟨false, 8189174155158988⟩, ⟨false, 8014864758989838⟩, ⟨false, 7849516411095457⟩, ⟨false, 7692554997866708⟩, ⟨false, 7543449352961321⟩, ⟨false, 7401707723237258⟩, ⟨false, 7266874543925977⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S25C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨321, 200⟩ ⟨331, 200⟩ ⟨405511, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S25C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S25C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN20S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S25C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN20S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S25C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S25C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN20S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S25C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN20S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S25C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ prawitzN20S25C0.hHi prawitzN20S25C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S25C0.highPanels = []))))))
    prawitzN20S25C0_fin

theorem prawitzN20S25C0_ok :
    checkHCellSpec [20] ⟨321, 200⟩ ⟨331, 200⟩ ⟨405511, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S25C0 = true :=
  checkHCellSpec_of_cons prawitzN20S25C0_20To39_ok

theorem prawitzN20Strip25_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip25 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip25_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip25 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip25_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S25C0] at hcell
  cases hcell with
  | head => exact prawitzN20S25C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip25_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip25 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip25_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip25 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip25_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S25C0] at hcell
  cases hcell with
  | head => exact prawitzN20S25C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S26C0_jsq :
    cellJsquareDI ⟨341, 200⟩ prawitzN20S26C0.zetaLo = some ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S26C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 0 prawitzN20S26C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1369, 8000⟩, [(⟨false, 20589691735670972⟩, ⟨false, 116855978121277633⟩), (⟨false, 20804827735936007⟩, ⟨false, 114902561529015522⟩), (⟨false, 20984996944799824⟩, ⟨false, 113024165057718397⟩), (⟨false, 21133487440901046⟩, ⟨false, 111217421400986769⟩), (⟨false, 21253308872904562⟩, ⟨false, 109478353527516703⟩), (⟨false, 21347215170544341⟩, ⟨false, 107803590309726414⟩), (⟨false, 21417725435956560⟩, ⟨false, 106189953516929732⟩), (⟨false, 21467151552283199⟩, ⟨false, 104634451251002608⟩), (⟨false, 21497647756697811⟩, ⟨false, 103134253226824235⟩), (⟨false, 21511089452956249⟩, ⟨false, 101686688998502756⟩), (⟨false, 21509234034915250⟩, ⟨false, 100289239905361890⟩), (⟨false, 21493685886189837⟩, ⟨false, 98939527700871611⟩), (⟨false, 21465909016084922⟩, ⟨false, 97635306004514751⟩), (⟨false, 21427238676141499⟩, ⟨false, 96374452303882547⟩), (⟨false, 21378892038494044⟩, ⟨false, 95155399609098653⟩), (⟨false, 21321978010819806⟩, ⟨false, 93975849013843849⟩), (⟨false, 21257506256749018⟩, ⟨false, 92833989450724745⟩), (⟨false, 21186395485157905⟩, ⟨false, 91728123176713226⟩), (⟨false, 21109481066747814⟩, ⟨false, 90656643385816005⟩), (⟨false, 21027544753112083⟩, ⟨false, 89618035723462993⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S26C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 1 prawitzN20S26C0.lowPanels =
      [some ⟨⟨1369, 8000⟩, ⟨7, 25⟩, [(⟨false, 11487910487674300⟩, ⟨false, 7025664500093831⟩), (⟨false, 10651388908974110⟩, ⟨false, 6233562677427901⟩), (⟨false, 9865382545017738⟩, ⟨false, 5536264427688292⟩), (⟨false, 9129337479883423⟩, ⟨false, 4921674284428965⟩), (⟨false, 8442010704247713⟩, ⟨false, 4379341814713249⟩), (⟨false, 7791821406590572⟩, ⟨false, 3900224157979836⟩), (⟨false, 7175213573277159⟩, ⟨false, 3476484672967401⟩), (⟨false, 6608585468765584⟩, ⟨false, 3101321960216047⟩), (⟨false, 6087699960203888⟩, ⟨false, 2768824469627816⟩), (⟨false, 5608713515530247⟩, ⟨false, 2473846685532927⟩), (⟨false, 5168133045689556⟩, ⟨false, 2211903533074172⟩), (⟨false, 4762778664582349⟩, ⟨false, 1979080192091743⟩), (⟨false, 4389751375397294⟩, ⟨false, 1771954956719900⟩), (⟨false, 4046404879149827⟩, ⟨false, 1587533156001986⟩), (⟨false, 3730320851248821⟩, ⟨false, 1423190465721510⟩), (⟨false, 3439287152223295⟩, ⟨false, 1276624204861218⟩), (⟨false, 3168282534535014⟩, ⟨false, 1145811430348122⟩), (⟨false, 2913074125807608⟩, ⟨false, 1028972828231561⟩), (⟨false, 2679573747227891⟩, ⟨false, 924541554147653⟩), (⟨false, 2465759924424256⟩, ⟨false, 831136305800418⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S26C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 0 prawitzN20S26C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨199, 256⟩, [⟨false, 3158078508835508⟩, ⟨false, 2650508576704452⟩, ⟨false, 2233626621698534⟩, ⟨false, 1889518671493976⟩, ⟨false, 1604130847396664⟩, ⟨false, 1366377159467603⟩, ⟨false, 1167465003484292⟩, ⟨false, 1000383005918098⟩, ⟨false, 859510386777465⟩, ⟨false, 740317629474432⟩, ⟨false, 639136031626369⟩, ⟨false, 552979433092041⟩, ⟨false, 479405635947433⟩, ⟨false, 416408150094163⟩, ⟨false, 362331211470386⟩, ⟨false, 315802741086572⟩, ⟨false, 275681198150445⟩, ⟨false, 241013243258229⟩, ⟨false, 210999851451653⟩, ⟨false, 184969061162492⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S26C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 1 prawitzN20S26C0.highPanels =
      [some ⟨⟨199, 256⟩, ⟨1023, 1024⟩, [⟨false, 14092217388707713⟩, ⟨false, 13717570598851621⟩, ⟨false, 13362934312265419⟩, ⟨false, 13027022640806168⟩, ⟨false, 12708641408973826⟩, ⟨false, 12406681192165619⟩, ⟨false, 12120604632454724⟩, ⟨false, 11849507173188210⟩, ⟨false, 11592014595709605⟩, ⟨false, 11347296238346035⟩, ⟨false, 11114578819934760⟩, ⟨false, 10893142175825939⟩, ⟨false, 10682315325687909⟩, ⟨false, 10481472846503143⟩, ⟨false, 10290031526321665⟩, ⟨false, 10107447276336386⟩, ⟨false, 9933212280676735⟩, ⟨false, 9766852364997052⟩, ⟨false, 9607924566477103⟩, ⟨false, 9456014889265556⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S26C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ ⟨341, 200⟩ ⟨798789, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S26C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1369, 8000⟩, [(⟨false, 20589691735670972⟩, ⟨false, 116855978121277633⟩), (⟨false, 20804827735936007⟩, ⟨false, 114902561529015522⟩), (⟨false, 20984996944799824⟩, ⟨false, 113024165057718397⟩), (⟨false, 21133487440901046⟩, ⟨false, 111217421400986769⟩), (⟨false, 21253308872904562⟩, ⟨false, 109478353527516703⟩), (⟨false, 21347215170544341⟩, ⟨false, 107803590309726414⟩), (⟨false, 21417725435956560⟩, ⟨false, 106189953516929732⟩), (⟨false, 21467151552283199⟩, ⟨false, 104634451251002608⟩), (⟨false, 21497647756697811⟩, ⟨false, 103134253226824235⟩), (⟨false, 21511089452956249⟩, ⟨false, 101686688998502756⟩), (⟨false, 21509234034915250⟩, ⟨false, 100289239905361890⟩), (⟨false, 21493685886189837⟩, ⟨false, 98939527700871611⟩), (⟨false, 21465909016084922⟩, ⟨false, 97635306004514751⟩), (⟨false, 21427238676141499⟩, ⟨false, 96374452303882547⟩), (⟨false, 21378892038494044⟩, ⟨false, 95155399609098653⟩), (⟨false, 21321978010819806⟩, ⟨false, 93975849013843849⟩), (⟨false, 21257506256749018⟩, ⟨false, 92833989450724745⟩), (⟨false, 21186395485157905⟩, ⟨false, 91728123176713226⟩), (⟨false, 21109481066747814⟩, ⟨false, 90656643385816005⟩), (⟨false, 21027544753112083⟩, ⟨false, 89618035723462993⟩)]⟩,
      some ⟨⟨1369, 8000⟩, ⟨7, 25⟩, [(⟨false, 11487910487674300⟩, ⟨false, 7025664500093831⟩), (⟨false, 10651388908974110⟩, ⟨false, 6233562677427901⟩), (⟨false, 9865382545017738⟩, ⟨false, 5536264427688292⟩), (⟨false, 9129337479883423⟩, ⟨false, 4921674284428965⟩), (⟨false, 8442010704247713⟩, ⟨false, 4379341814713249⟩), (⟨false, 7791821406590572⟩, ⟨false, 3900224157979836⟩), (⟨false, 7175213573277159⟩, ⟨false, 3476484672967401⟩), (⟨false, 6608585468765584⟩, ⟨false, 3101321960216047⟩), (⟨false, 6087699960203888⟩, ⟨false, 2768824469627816⟩), (⟨false, 5608713515530247⟩, ⟨false, 2473846685532927⟩), (⟨false, 5168133045689556⟩, ⟨false, 2211903533074172⟩), (⟨false, 4762778664582349⟩, ⟨false, 1979080192091743⟩), (⟨false, 4389751375397294⟩, ⟨false, 1771954956719900⟩), (⟨false, 4046404879149827⟩, ⟨false, 1587533156001986⟩), (⟨false, 3730320851248821⟩, ⟨false, 1423190465721510⟩), (⟨false, 3439287152223295⟩, ⟨false, 1276624204861218⟩), (⟨false, 3168282534535014⟩, ⟨false, 1145811430348122⟩), (⟨false, 2913074125807608⟩, ⟨false, 1028972828231561⟩), (⟨false, 2679573747227891⟩, ⟨false, 924541554147653⟩), (⟨false, 2465759924424256⟩, ⟨false, 831136305800418⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨199, 256⟩, [⟨false, 3158078508835508⟩, ⟨false, 2650508576704452⟩, ⟨false, 2233626621698534⟩, ⟨false, 1889518671493976⟩, ⟨false, 1604130847396664⟩, ⟨false, 1366377159467603⟩, ⟨false, 1167465003484292⟩, ⟨false, 1000383005918098⟩, ⟨false, 859510386777465⟩, ⟨false, 740317629474432⟩, ⟨false, 639136031626369⟩, ⟨false, 552979433092041⟩, ⟨false, 479405635947433⟩, ⟨false, 416408150094163⟩, ⟨false, 362331211470386⟩, ⟨false, 315802741086572⟩, ⟨false, 275681198150445⟩, ⟨false, 241013243258229⟩, ⟨false, 210999851451653⟩, ⟨false, 184969061162492⟩]⟩,
      some ⟨⟨199, 256⟩, ⟨1023, 1024⟩, [⟨false, 14092217388707713⟩, ⟨false, 13717570598851621⟩, ⟨false, 13362934312265419⟩, ⟨false, 13027022640806168⟩, ⟨false, 12708641408973826⟩, ⟨false, 12406681192165619⟩, ⟨false, 12120604632454724⟩, ⟨false, 11849507173188210⟩, ⟨false, 11592014595709605⟩, ⟨false, 11347296238346035⟩, ⟨false, 11114578819934760⟩, ⟨false, 10893142175825939⟩, ⟨false, 10682315325687909⟩, ⟨false, 10481472846503143⟩, ⟨false, 10290031526321665⟩, ⟨false, 10107447276336386⟩, ⟨false, 9933212280676735⟩, ⟨false, 9766852364997052⟩, ⟨false, 9607924566477103⟩, ⟨false, 9456014889265556⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S26C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨331, 200⟩ ⟨341, 200⟩ ⟨798789, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S26C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S26C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 0 prawitzN20S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S26C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 1 prawitzN20S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S26C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S26C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 0 prawitzN20S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S26C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val 1 prawitzN20S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S26C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ prawitzN20S26C0.hHi prawitzN20S26C0.c ⟨⟨false, 72664835664029600⟩, ⟨false, 72664835664029602⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S26C0.highPanels = []))))))
    prawitzN20S26C0_fin

theorem prawitzN20S26C0_ok :
    checkHCellSpec [20] ⟨331, 200⟩ ⟨341, 200⟩ ⟨798789, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S26C0 = true :=
  checkHCellSpec_of_cons prawitzN20S26C0_20To39_ok

theorem prawitzN20Strip26_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip26 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip26_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip26 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip26_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S26C0] at hcell
  cases hcell with
  | head => exact prawitzN20S26C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip26_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip26 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip26_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip26 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip26_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S26C0] at hcell
  cases hcell with
  | head => exact prawitzN20S26C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S27C0_jsq :
    cellJsquareDI ⟨351, 200⟩ prawitzN20S27C0.zetaLo = some ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S27C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN20S27C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1273, 8000⟩, [(⟨false, 19213749428089000⟩, ⟨false, 114404852257350103⟩), (⟨false, 19494047438434386⟩, ⟨false, 112635415314322414⟩), (⟨false, 19740983670842642⟩, ⟨false, 110927114853934186⟩), (⟨false, 19957212412652557⟩, ⟨false, 109277211620015299⟩), (⟨false, 20145194566038537⟩, ⟨false, 107683097314341787⟩), (⟨false, 20307211285043422⟩, ⟨false, 106142298852688188⟩), (⟨false, 20445376666208356⟩, ⟨false, 104652614912107036⟩), (⟨false, 20561649557869198⟩, ⟨false, 103211877722849843⟩), (⟨false, 20657844548742706⟩, ⟨false, 101817780360110166⟩), (⟨false, 20735642192281652⟩, ⟨false, 100468309958584062⟩), (⟨false, 20796598519416366⟩, ⟨false, 99161553577823994⟩), (⟨false, 20842168784429376⟩, ⟨false, 97895697612657506⟩), (⟨false, 20873710292628427⟩, ⟨false, 96669009436181308⟩), (⟨false, 20892423075839168⟩, ⟨false, 95479843986286667⟩), (⟨false, 20899447782228187⟩, ⟨false, 94326637204505193⟩), (⟨false, 20895839021618136⟩, ⟨false, 93207900946313637⟩), (⟨false, 20882571528405942⟩, ⟨false, 92122218958827680⟩), (⟨false, 20860545893032501⟩, ⟨false, 91068243083797452⟩), (⟨false, 20830593891833609⟩, ⟨false, 90044689672801983⟩), (⟨false, 20793483443055677⟩, ⟨false, 89050643807433096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S27C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN20S27C0.lowPanels =
      [some ⟨⟨1273, 8000⟩, ⟨13, 50⟩, [(⟨false, 13530058474842207⟩, ⟨false, 9215821497045673⟩), (⟨false, 12740070563751420⟩, ⟨false, 8291192280618957⟩), (⟨false, 11981402026934723⟩, ⟨false, 7465610497674284⟩), (⟨false, 11256123328092570⟩, ⟨false, 6727727366526194⟩), (⟨false, 10565393693800608⟩, ⟨false, 6067580847837418⟩), (⟨false, 9909660386850279⟩, ⟨false, 5476416172102334⟩), (⟨false, 9288820466804968⟩, ⟨false, 4946530749048953⟩), (⟨false, 8702351710841786⟩, ⟨false, 4471140013900154⟩), (⟨false, 8149418212117089⟩, ⟨false, 4044261267505095⟩), (⟨false, 7628955214349459⟩, ⟨false, 3660612994475217⟩), (⟨false, 7139736946689539⟩, ⟨false, 3315527507032149⟩), (⟨false, 6668061262088703⟩, ⟨false, 3004875071935719⟩), (⟨false, 6225156921380564⟩, ⟨false, 2724997941764234⟩), (⟨false, 5813068047559654⟩, ⟨false, 2472652936868550⟩), (⟨false, 5429518405139132⟩, ⟨false, 2244961416360729⟩), (⟨false, 5072416835846801⟩, ⟨false, 2039365640477993⟩), (⟨false, 4739839601991932⟩, ⟨false, 1853590666778486⟩), (⟨false, 4430014817029595⟩, ⟨false, 1685611042433891⟩), (⟨false, 4141308662745254⟩, ⟨false, 1533621657401994⟩), (⟨false, 3872213141388106⟩, ⟨false, 1396012211049639⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S27C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN20S27C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1639, 2048⟩, [⟨false, 6631192425888246⟩, ⟨false, 5781975053542136⟩, ⟨false, 5065386907247547⟩, ⟨false, 4457585959204810⟩, ⟨false, 3939500874104427⟩, ⟨false, 3495795117959798⟩, ⟨false, 3114070188514011⟩, ⟨false, 2784250199354397⟩, ⟨false, 2498104489403877⟩, ⟨false, 2248875665114673⟩, ⟨false, 2030988483707274⟩, ⟨false, 1839820963779957⟩, ⟨false, 1671523587872526⟩, ⟨false, 1522875825608722⟩, ⟨false, 1391171740372222⟩, ⟨false, 1274128357463792⟩, ⟨false, 1169811923208965⟩, ⟨false, 1076578288264631⟩, ⟨false, 993024490524313⟩, ⟨false, 917949257773943⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S27C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN20S27C0.highPanels =
      [some ⟨⟨1639, 2048⟩, ⟨1023, 1024⟩, [⟨false, 15149965388318758⟩, ⟨false, 14887527282991634⟩, ⟨false, 14635101450494476⟩, ⟨false, 14391897611893628⟩, ⟨false, 14157521983366271⟩, ⟨false, 13931599129627290⟩, ⟨false, 13713771064206728⟩, ⟨false, 13503696395261220⟩, ⟨false, 13301049514565453⟩, ⟨false, 13106290977305781⟩, ⟨false, 12918439439326795⟩, ⟨false, 12737175064449831⟩, ⟨false, 12562227522967885⟩, ⟨false, 12393338804162843⟩, ⟨false, 12230262620946166⟩, ⟨false, 12072763844332559⟩, ⟨false, 11920617966215778⟩, ⟨false, 11773610588995611⟩, ⟨false, 11631536940680843⟩, ⟨false, 11494201414164590⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S27C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ ⟨351, 200⟩ ⟨786833, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S27C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1273, 8000⟩, [(⟨false, 19213749428089000⟩, ⟨false, 114404852257350103⟩), (⟨false, 19494047438434386⟩, ⟨false, 112635415314322414⟩), (⟨false, 19740983670842642⟩, ⟨false, 110927114853934186⟩), (⟨false, 19957212412652557⟩, ⟨false, 109277211620015299⟩), (⟨false, 20145194566038537⟩, ⟨false, 107683097314341787⟩), (⟨false, 20307211285043422⟩, ⟨false, 106142298852688188⟩), (⟨false, 20445376666208356⟩, ⟨false, 104652614912107036⟩), (⟨false, 20561649557869198⟩, ⟨false, 103211877722849843⟩), (⟨false, 20657844548742706⟩, ⟨false, 101817780360110166⟩), (⟨false, 20735642192281652⟩, ⟨false, 100468309958584062⟩), (⟨false, 20796598519416366⟩, ⟨false, 99161553577823994⟩), (⟨false, 20842168784429376⟩, ⟨false, 97895697612657506⟩), (⟨false, 20873710292628427⟩, ⟨false, 96669009436181308⟩), (⟨false, 20892423075839168⟩, ⟨false, 95479843986286667⟩), (⟨false, 20899447782228187⟩, ⟨false, 94326637204505193⟩), (⟨false, 20895839021618136⟩, ⟨false, 93207900946313637⟩), (⟨false, 20882571528405942⟩, ⟨false, 92122218958827680⟩), (⟨false, 20860545893032501⟩, ⟨false, 91068243083797452⟩), (⟨false, 20830593891833609⟩, ⟨false, 90044689672801983⟩), (⟨false, 20793483443055677⟩, ⟨false, 89050643807433096⟩)]⟩,
      some ⟨⟨1273, 8000⟩, ⟨13, 50⟩, [(⟨false, 13530058474842207⟩, ⟨false, 9215821497045673⟩), (⟨false, 12740070563751420⟩, ⟨false, 8291192280618957⟩), (⟨false, 11981402026934723⟩, ⟨false, 7465610497674284⟩), (⟨false, 11256123328092570⟩, ⟨false, 6727727366526194⟩), (⟨false, 10565393693800608⟩, ⟨false, 6067580847837418⟩), (⟨false, 9909660386850279⟩, ⟨false, 5476416172102334⟩), (⟨false, 9288820466804968⟩, ⟨false, 4946530749048953⟩), (⟨false, 8702351710841786⟩, ⟨false, 4471140013900154⟩), (⟨false, 8149418212117089⟩, ⟨false, 4044261267505095⟩), (⟨false, 7628955214349459⟩, ⟨false, 3660612994475217⟩), (⟨false, 7139736946689539⟩, ⟨false, 3315527507032149⟩), (⟨false, 6668061262088703⟩, ⟨false, 3004875071935719⟩), (⟨false, 6225156921380564⟩, ⟨false, 2724997941764234⟩), (⟨false, 5813068047559654⟩, ⟨false, 2472652936868550⟩), (⟨false, 5429518405139132⟩, ⟨false, 2244961416360729⟩), (⟨false, 5072416835846801⟩, ⟨false, 2039365640477993⟩), (⟨false, 4739839601991932⟩, ⟨false, 1853590666778486⟩), (⟨false, 4430014817029595⟩, ⟨false, 1685611042433891⟩), (⟨false, 4141308662745254⟩, ⟨false, 1533621657401994⟩), (⟨false, 3872213141388106⟩, ⟨false, 1396012211049639⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1639, 2048⟩, [⟨false, 6631192425888246⟩, ⟨false, 5781975053542136⟩, ⟨false, 5065386907247547⟩, ⟨false, 4457585959204810⟩, ⟨false, 3939500874104427⟩, ⟨false, 3495795117959798⟩, ⟨false, 3114070188514011⟩, ⟨false, 2784250199354397⟩, ⟨false, 2498104489403877⟩, ⟨false, 2248875665114673⟩, ⟨false, 2030988483707274⟩, ⟨false, 1839820963779957⟩, ⟨false, 1671523587872526⟩, ⟨false, 1522875825608722⟩, ⟨false, 1391171740372222⟩, ⟨false, 1274128357463792⟩, ⟨false, 1169811923208965⟩, ⟨false, 1076578288264631⟩, ⟨false, 993024490524313⟩, ⟨false, 917949257773943⟩]⟩,
      some ⟨⟨1639, 2048⟩, ⟨1023, 1024⟩, [⟨false, 15149965388318758⟩, ⟨false, 14887527282991634⟩, ⟨false, 14635101450494476⟩, ⟨false, 14391897611893628⟩, ⟨false, 14157521983366271⟩, ⟨false, 13931599129627290⟩, ⟨false, 13713771064206728⟩, ⟨false, 13503696395261220⟩, ⟨false, 13301049514565453⟩, ⟨false, 13106290977305781⟩, ⟨false, 12918439439326795⟩, ⟨false, 12737175064449831⟩, ⟨false, 12562227522967885⟩, ⟨false, 12393338804162843⟩, ⟨false, 12230262620946166⟩, ⟨false, 12072763844332559⟩, ⟨false, 11920617966215778⟩, ⟨false, 11773610588995611⟩, ⟨false, 11631536940680843⟩, ⟨false, 11494201414164590⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S27C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨341, 200⟩ ⟨351, 200⟩ ⟨786833, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S27C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S27C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN20S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S27C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN20S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S27C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S27C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN20S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S27C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN20S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S27C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ prawitzN20S27C0.hHi prawitzN20S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S27C0.highPanels = []))))))
    prawitzN20S27C0_fin

theorem prawitzN20S27C0_ok :
    checkHCellSpec [20] ⟨341, 200⟩ ⟨351, 200⟩ ⟨786833, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S27C0 = true :=
  checkHCellSpec_of_cons prawitzN20S27C0_20To39_ok

theorem prawitzN20Strip27_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip27 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip27_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip27 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip27_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S27C0] at hcell
  cases hcell with
  | head => exact prawitzN20S27C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip27_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip27 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip27_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip27 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip27_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S27C0] at hcell
  cases hcell with
  | head => exact prawitzN20S27C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S28C0_jsq :
    cellJsquareDI ⟨361, 200⟩ prawitzN20S28C0.zetaLo = some ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S28C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 0 prawitzN20S28C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 18612795454696038⟩, ⟨false, 112643162405954401⟩), (⟨false, 18931261801545747⟩, ⟨false, 110993002701573583⟩), (⟨false, 19217479829157151⟩, ⟨false, 109396046720694984⟩), (⟨false, 19473763800825565⟩, ⟨false, 107850023267716498⟩), (⟨false, 19702282506586009⟩, ⟨false, 106352827919157912⟩), (⟨false, 19905043704859364⟩, ⟨false, 104902454947772577⟩), (⟨false, 20083929655648162⟩, ⟨false, 103496992680280286⟩), (⟨false, 20240697110417410⟩, ⟨false, 102134679390577924⟩), (⟨false, 20376985374008546⟩, ⟨false, 100813773999430660⟩), (⟨false, 20494336528769771⟩, ⟨false, 99532561940894704⟩), (⟨false, 20594167507831560⟩, ⟨false, 98289459975787909⟩), (⟨false, 20677808118887899⟩, ⟨false, 97082957286354709⟩), (⟨false, 20746498933037779⟩, ⟨false, 95911613073034655⟩), (⟨false, 20801396377526535⟩, ⟨false, 94774049911373553⟩), (⟨false, 20843578189995244⟩, ⟨false, 93668953283011211⟩), (⟨false, 20874048527653840⟩, ⟨false, 92595068070909367⟩), (⟨false, 20893749603284381⟩, ⟨false, 91551310194250464⟩), (⟨false, 20903554597118342⟩, ⟨false, 90536435018579629⟩), (⟨false, 20904267526691062⟩, ⟨false, 89549337544444298⟩), (⟨false, 20896643228672680⟩, ⟨false, 88588971738525344⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S28C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 1 prawitzN20S28C0.lowPanels =
      [some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 15498823210463628⟩, ⟨false, 10965328576516168⟩), (⟨false, 14652142267834075⟩, ⟨false, 9922079856402209⟩), (⟨false, 13834649939273541⟩, ⟨false, 8985996253799049⟩), (⟨false, 13049100658265480⟩, ⟨false, 8145175010490885⟩), (⟨false, 12297240571394606⟩, ⟨false, 7389136916423225⟩), (⟨false, 11580018033485999⟩, ⟨false, 6708644574791975⟩), (⟨false, 10897755449819330⟩, ⟨false, 6095545162504677⟩), (⟨false, 10250289237104418⟩, ⟨false, 5542634238026755⟩), (⟨false, 9637083513058437⟩, ⟨false, 5043537650685390⟩), (⟨false, 9048315704874574⟩, ⟨false, 4592609032515881⟩), (⟨false, 8490107954830877⟩, ⟨false, 4184840717148767⟩), (⟨false, 7966667774960711⟩, ⟨false, 3815786239724798⟩), (⟨false, 7475903558362595⟩, ⟨false, 3481492835566832⟩), (⟨false, 7015834610842531⟩, ⟨false, 3178442580249910⟩), (⟨false, 6584587531616850⟩, ⟨false, 2903501005644809⟩), (⟨false, 6180392369815502⟩, ⟨false, 2653872190420572⟩), (⟨false, 5801578620332912⟩, ⟨false, 2427059463572978⟩), (⟨false, 5441369032903358⟩, ⟨false, 2220830979354019⟩), (⟨false, 5102970546606289⟩, ⟨false, 2033189524525482⟩), (⟨false, 4787096190119415⟩, ⟨false, 1862346006704345⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S28C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 0 prawitzN20S28C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1583, 2048⟩, [⟨false, 6536663142465328⟩, ⟨false, 5653493459061971⟩, ⟨false, 4910186368023974⟩, ⟨false, 4281502352102941⟩, ⟨false, 3747225424609820⟩, ⟨false, 3291089298844719⟩, ⟨false, 2899945464416332⟩, ⟨false, 2563116487957608⟩, ⟨false, 2271891542289363⟩, ⟨false, 2019131472212426⟩, ⟨false, 1798958478044829⟩, ⟨false, 1606511373677687⟩, ⟨false, 1437751827019226⟩, ⟨false, 1289310370243302⟩, ⟨false, 1158363539269090⟩, ⟨false, 1042535464133875⟩, ⟨false, 939818732760193⟩, ⟨false, 848510501582221⟩, ⟨false, 767160711554451⟩, ⟨false, 694529950562578⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S28C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 1 prawitzN20S28C0.highPanels =
      [some ⟨⟨1583, 2048⟩, ⟨1023, 1024⟩, [⟨false, 19099073444216843⟩, ⟨false, 18757509559899060⟩, ⟨false, 18429551405337290⟩, ⟨false, 18114700012576765⟩, ⟨false, 17812764498140709⟩, ⟨false, 17522635171852453⟩, ⟨false, 17243758889396918⟩, ⟨false, 16975611165739862⟩, ⟨false, 16717694599843336⟩, ⟨false, 16469537389206958⟩, ⟨false, 16230691928988691⟩, ⟨false, 16000733490770236⟩, ⟨false, 15779620580875628⟩, ⟨false, 15566897203089145⟩, ⟨false, 15361946303906977⟩, ⟨false, 15164422556329096⟩, ⟨false, 14973997954072566⟩, ⟨false, 14790360879571085⟩, ⟨false, 14613215224364631⟩, ⟨false, 14442279558849535⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S28C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ ⟨361, 200⟩ ⟨775149, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S28C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 18612795454696038⟩, ⟨false, 112643162405954401⟩), (⟨false, 18931261801545747⟩, ⟨false, 110993002701573583⟩), (⟨false, 19217479829157151⟩, ⟨false, 109396046720694984⟩), (⟨false, 19473763800825565⟩, ⟨false, 107850023267716498⟩), (⟨false, 19702282506586009⟩, ⟨false, 106352827919157912⟩), (⟨false, 19905043704859364⟩, ⟨false, 104902454947772577⟩), (⟨false, 20083929655648162⟩, ⟨false, 103496992680280286⟩), (⟨false, 20240697110417410⟩, ⟨false, 102134679390577924⟩), (⟨false, 20376985374008546⟩, ⟨false, 100813773999430660⟩), (⟨false, 20494336528769771⟩, ⟨false, 99532561940894704⟩), (⟨false, 20594167507831560⟩, ⟨false, 98289459975787909⟩), (⟨false, 20677808118887899⟩, ⟨false, 97082957286354709⟩), (⟨false, 20746498933037779⟩, ⟨false, 95911613073034655⟩), (⟨false, 20801396377526535⟩, ⟨false, 94774049911373553⟩), (⟨false, 20843578189995244⟩, ⟨false, 93668953283011211⟩), (⟨false, 20874048527653840⟩, ⟨false, 92595068070909367⟩), (⟨false, 20893749603284381⟩, ⟨false, 91551310194250464⟩), (⟨false, 20903554597118342⟩, ⟨false, 90536435018579629⟩), (⟨false, 20904267526691062⟩, ⟨false, 89549337544444298⟩), (⟨false, 20896643228672680⟩, ⟨false, 88588971738525344⟩)]⟩,
      some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 15498823210463628⟩, ⟨false, 10965328576516168⟩), (⟨false, 14652142267834075⟩, ⟨false, 9922079856402209⟩), (⟨false, 13834649939273541⟩, ⟨false, 8985996253799049⟩), (⟨false, 13049100658265480⟩, ⟨false, 8145175010490885⟩), (⟨false, 12297240571394606⟩, ⟨false, 7389136916423225⟩), (⟨false, 11580018033485999⟩, ⟨false, 6708644574791975⟩), (⟨false, 10897755449819330⟩, ⟨false, 6095545162504677⟩), (⟨false, 10250289237104418⟩, ⟨false, 5542634238026755⟩), (⟨false, 9637083513058437⟩, ⟨false, 5043537650685390⟩), (⟨false, 9048315704874574⟩, ⟨false, 4592609032515881⟩), (⟨false, 8490107954830877⟩, ⟨false, 4184840717148767⟩), (⟨false, 7966667774960711⟩, ⟨false, 3815786239724798⟩), (⟨false, 7475903558362595⟩, ⟨false, 3481492835566832⟩), (⟨false, 7015834610842531⟩, ⟨false, 3178442580249910⟩), (⟨false, 6584587531616850⟩, ⟨false, 2903501005644809⟩), (⟨false, 6180392369815502⟩, ⟨false, 2653872190420572⟩), (⟨false, 5801578620332912⟩, ⟨false, 2427059463572978⟩), (⟨false, 5441369032903358⟩, ⟨false, 2220830979354019⟩), (⟨false, 5102970546606289⟩, ⟨false, 2033189524525482⟩), (⟨false, 4787096190119415⟩, ⟨false, 1862346006704345⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1583, 2048⟩, [⟨false, 6536663142465328⟩, ⟨false, 5653493459061971⟩, ⟨false, 4910186368023974⟩, ⟨false, 4281502352102941⟩, ⟨false, 3747225424609820⟩, ⟨false, 3291089298844719⟩, ⟨false, 2899945464416332⟩, ⟨false, 2563116487957608⟩, ⟨false, 2271891542289363⟩, ⟨false, 2019131472212426⟩, ⟨false, 1798958478044829⟩, ⟨false, 1606511373677687⟩, ⟨false, 1437751827019226⟩, ⟨false, 1289310370243302⟩, ⟨false, 1158363539269090⟩, ⟨false, 1042535464133875⟩, ⟨false, 939818732760193⟩, ⟨false, 848510501582221⟩, ⟨false, 767160711554451⟩, ⟨false, 694529950562578⟩]⟩,
      some ⟨⟨1583, 2048⟩, ⟨1023, 1024⟩, [⟨false, 19099073444216843⟩, ⟨false, 18757509559899060⟩, ⟨false, 18429551405337290⟩, ⟨false, 18114700012576765⟩, ⟨false, 17812764498140709⟩, ⟨false, 17522635171852453⟩, ⟨false, 17243758889396918⟩, ⟨false, 16975611165739862⟩, ⟨false, 16717694599843336⟩, ⟨false, 16469537389206958⟩, ⟨false, 16230691928988691⟩, ⟨false, 16000733490770236⟩, ⟨false, 15779620580875628⟩, ⟨false, 15566897203089145⟩, ⟨false, 15361946303906977⟩, ⟨false, 15164422556329096⟩, ⟨false, 14973997954072566⟩, ⟨false, 14790360879571085⟩, ⟨false, 14613215224364631⟩, ⟨false, 14442279558849535⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S28C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨351, 200⟩ ⟨361, 200⟩ ⟨775149, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S28C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S28C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 0 prawitzN20S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S28C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 1 prawitzN20S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S28C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S28C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 0 prawitzN20S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S28C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val 1 prawitzN20S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S28C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ prawitzN20S28C0.hHi prawitzN20S28C0.c ⟨⟨false, 85097425375687107⟩, ⟨false, 85097425375687108⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S28C0.highPanels = []))))))
    prawitzN20S28C0_fin

theorem prawitzN20S28C0_ok :
    checkHCellSpec [20] ⟨351, 200⟩ ⟨361, 200⟩ ⟨775149, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S28C0 = true :=
  checkHCellSpec_of_cons prawitzN20S28C0_20To39_ok

theorem prawitzN20Strip28_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip28 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip28_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip28 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip28_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S28C0] at hcell
  cases hcell with
  | head => exact prawitzN20S28C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip28_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip28 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip28_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip28 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip28_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S28C0] at hcell
  cases hcell with
  | head => exact prawitzN20S28C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S29C0_jsq :
    cellJsquareDI ⟨371, 200⟩ prawitzN20S29C0.zetaLo = some ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S29C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN20S29C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9377, 64000⟩, [(⟨false, 18147460162514123⟩, ⟨false, 111141906654850994⟩), (⟨false, 18492647233809573⟩, ⟨false, 109583633752120204⟩), (⟨false, 18806715612023914⟩, ⟨false, 108072774307339427⟩), (⟨false, 19091724104509371⟩, ⟨false, 106607484224186855⟩), (⟨false, 19349605155042929⟩, ⟨false, 105185991873402505⟩), (⟨false, 19582172378006594⟩, ⟨false, 103806606175916663⟩), (⟨false, 19791127649945722⟩, ⟨false, 102467856726532816⟩), (⟨false, 19978067784278052⟩, ⟨false, 101168258928010693⟩), (⟨false, 20144490813434366⟩, ⟨false, 99906144406083745⟩), (⟨false, 20291801901305910⟩, ⟨false, 98680097142753213⟩), (⟨false, 20421318907549117⟩, ⟨false, 97488762069240874⟩), (⟨false, 20534297587392671⟩, ⟨false, 96330847025398664⟩), (⟨false, 20631915666484732⟩, ⟨false, 95205106784791303⟩), (⟨false, 20715226962093498⟩, ⟨false, 94110351867345684⟩), (⟨false, 20785249663304852⟩, ⟨false, 93045444058576780⟩), (⟨false, 20842937916208046⟩, ⟨false, 92009293264079184⟩), (⟨false, 20889185687012228⟩, ⟨false, 91000855304138553⟩), (⟨false, 20924830396671636⟩, ⟨false, 90019129814714792⟩), (⟨false, 20950656340383097⟩, ⟨false, 89063158249486597⟩), (⟨false, 20967397904543603⟩, ⟨false, 88132021977918579⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S29C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN20S29C0.lowPanels =
      [some ⟨⟨9377, 64000⟩, ⟨13, 50⟩, [(⟨false, 17553730575753525⟩, ⟨false, 12459130921416141⟩), (⟨false, 16650059282650280⟩, ⟨false, 11322784844648790⟩), (⟨false, 15773686129110216⟩, ⟨false, 10299313734915191⟩), (⟨false, 14927945477186643⟩, ⟨false, 9376469755720222⟩), (⟨false, 14115076522561622⟩, ⟨false, 8543449703538282⟩), (⟨false, 13336446150618275⟩, ⟨false, 7790711848163000⟩), (⟨false, 12592731342808096⟩, ⟨false, 7109817390996457⟩), (⟨false, 11884068164207761⟩, ⟨false, 6493293080036448⟩), (⟨false, 11210173166056228⟩, ⟨false, 5934512023748121⟩), (⟨false, 10566351140758942⟩, ⟨false, 5427590174334467⟩), (⟨false, 9939086712709816⟩, ⟨false, 4967296315565553⟩), (⟨false, 9350135125916166⟩, ⟨false, 4548973700946339⟩), (⟨false, 8797027449540582⟩, ⟨false, 4168471752767426⟩), (⟨false, 8277474190342140⟩, ⟨false, 3822086458407985⟩), (⟨false, 7789348796792103⟩, ⟨false, 3506508293000896⟩), (⟨false, 7330673220038826⟩, ⟨false, 3218776662187098⟩), (⟨false, 6899605209007762⟩, ⟨false, 2956239999382607⟩), (⟨false, 6494427073165624⟩, ⟨false, 2716520772321472⟩), (⟨false, 6113535692622133⟩, ⟨false, 2497484756643559⟩), (⟨false, 5755433593101099⟩, ⟨false, 2297214022532514⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S29C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN20S29C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3, 4⟩, [⟨false, 6470376732045771⟩, ⟨false, 5552564798694599⟩, ⟨false, 4783736249290419⟩, ⟨false, 4136986387857786⟩, ⟨false, 3590687125977695⟩, ⟨false, 3127385014686511⟩, ⟨false, 2732940589819195⟩, ⟨false, 2395854260790291⟩, ⟨false, 2106736746562357⟩, ⟨false, 1857891794265660⟩, ⟨false, 1642986341916947⟩, ⟨false, 1456788962736701⟩, ⟨false, 1294961774677520⟩, ⟨false, 1153894332681692⟩, ⟨false, 1030570583539048⟩, ⟨false, 922461936522190⟩, ⟨false, 827441025821638⟩, ⟨false, 743711918571408⟩, ⟨false, 669753435195189⟩, ⟨false, 604272958117047⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S29C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN20S29C0.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 22897065454210904⟩, ⟨false, 22482153386025034⟩, ⟨false, 22084318915629707⟩, ⟨false, 21702700053893874⟩, ⟨false, 21336482951612143⟩, ⟨false, 20984899047501495⟩, ⟨false, 20647409921672454⟩, ⟨false, 20323500434825136⟩, ⟨false, 20012194404991087⟩, ⟨false, 19712878308921291⟩, ⟨false, 19424972094595754⟩, ⟨false, 19147927228671338⟩, ⟨false, 18881224862754437⟩, ⟨false, 18624374111061162⟩, ⟨false, 18376910432502245⟩, ⟨false, 18138394110673912⟩, ⟨false, 17908695687292214⟩, ⟨false, 17687339974799338⟩, ⟨false, 17473771018000113⟩, ⟨false, 17268565238476504⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S29C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ ⟨371, 200⟩ ⟨763729, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S29C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨9377, 64000⟩, [(⟨false, 18147460162514123⟩, ⟨false, 111141906654850994⟩), (⟨false, 18492647233809573⟩, ⟨false, 109583633752120204⟩), (⟨false, 18806715612023914⟩, ⟨false, 108072774307339427⟩), (⟨false, 19091724104509371⟩, ⟨false, 106607484224186855⟩), (⟨false, 19349605155042929⟩, ⟨false, 105185991873402505⟩), (⟨false, 19582172378006594⟩, ⟨false, 103806606175916663⟩), (⟨false, 19791127649945722⟩, ⟨false, 102467856726532816⟩), (⟨false, 19978067784278052⟩, ⟨false, 101168258928010693⟩), (⟨false, 20144490813434366⟩, ⟨false, 99906144406083745⟩), (⟨false, 20291801901305910⟩, ⟨false, 98680097142753213⟩), (⟨false, 20421318907549117⟩, ⟨false, 97488762069240874⟩), (⟨false, 20534297587392671⟩, ⟨false, 96330847025398664⟩), (⟨false, 20631915666484732⟩, ⟨false, 95205106784791303⟩), (⟨false, 20715226962093498⟩, ⟨false, 94110351867345684⟩), (⟨false, 20785249663304852⟩, ⟨false, 93045444058576780⟩), (⟨false, 20842937916208046⟩, ⟨false, 92009293264079184⟩), (⟨false, 20889185687012228⟩, ⟨false, 91000855304138553⟩), (⟨false, 20924830396671636⟩, ⟨false, 90019129814714792⟩), (⟨false, 20950656340383097⟩, ⟨false, 89063158249486597⟩), (⟨false, 20967397904543603⟩, ⟨false, 88132021977918579⟩)]⟩,
      some ⟨⟨9377, 64000⟩, ⟨13, 50⟩, [(⟨false, 17553730575753525⟩, ⟨false, 12459130921416141⟩), (⟨false, 16650059282650280⟩, ⟨false, 11322784844648790⟩), (⟨false, 15773686129110216⟩, ⟨false, 10299313734915191⟩), (⟨false, 14927945477186643⟩, ⟨false, 9376469755720222⟩), (⟨false, 14115076522561622⟩, ⟨false, 8543449703538282⟩), (⟨false, 13336446150618275⟩, ⟨false, 7790711848163000⟩), (⟨false, 12592731342808096⟩, ⟨false, 7109817390996457⟩), (⟨false, 11884068164207761⟩, ⟨false, 6493293080036448⟩), (⟨false, 11210173166056228⟩, ⟨false, 5934512023748121⟩), (⟨false, 10566351140758942⟩, ⟨false, 5427590174334467⟩), (⟨false, 9939086712709816⟩, ⟨false, 4967296315565553⟩), (⟨false, 9350135125916166⟩, ⟨false, 4548973700946339⟩), (⟨false, 8797027449540582⟩, ⟨false, 4168471752767426⟩), (⟨false, 8277474190342140⟩, ⟨false, 3822086458407985⟩), (⟨false, 7789348796792103⟩, ⟨false, 3506508293000896⟩), (⟨false, 7330673220038826⟩, ⟨false, 3218776662187098⟩), (⟨false, 6899605209007762⟩, ⟨false, 2956239999382607⟩), (⟨false, 6494427073165624⟩, ⟨false, 2716520772321472⟩), (⟨false, 6113535692622133⟩, ⟨false, 2497484756643559⟩), (⟨false, 5755433593101099⟩, ⟨false, 2297214022532514⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3, 4⟩, [⟨false, 6470376732045771⟩, ⟨false, 5552564798694599⟩, ⟨false, 4783736249290419⟩, ⟨false, 4136986387857786⟩, ⟨false, 3590687125977695⟩, ⟨false, 3127385014686511⟩, ⟨false, 2732940589819195⟩, ⟨false, 2395854260790291⟩, ⟨false, 2106736746562357⟩, ⟨false, 1857891794265660⟩, ⟨false, 1642986341916947⟩, ⟨false, 1456788962736701⟩, ⟨false, 1294961774677520⟩, ⟨false, 1153894332681692⟩, ⟨false, 1030570583539048⟩, ⟨false, 922461936522190⟩, ⟨false, 827441025821638⟩, ⟨false, 743711918571408⟩, ⟨false, 669753435195189⟩, ⟨false, 604272958117047⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 22897065454210904⟩, ⟨false, 22482153386025034⟩, ⟨false, 22084318915629707⟩, ⟨false, 21702700053893874⟩, ⟨false, 21336482951612143⟩, ⟨false, 20984899047501495⟩, ⟨false, 20647409921672454⟩, ⟨false, 20323500434825136⟩, ⟨false, 20012194404991087⟩, ⟨false, 19712878308921291⟩, ⟨false, 19424972094595754⟩, ⟨false, 19147927228671338⟩, ⟨false, 18881224862754437⟩, ⟨false, 18624374111061162⟩, ⟨false, 18376910432502245⟩, ⟨false, 18138394110673912⟩, ⟨false, 17908695687292214⟩, ⟨false, 17687339974799338⟩, ⟨false, 17473771018000113⟩, ⟨false, 17268565238476504⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S29C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨361, 200⟩ ⟨371, 200⟩ ⟨763729, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S29C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S29C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN20S29C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S29C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN20S29C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S29C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S29C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN20S29C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S29C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN20S29C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S29C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ prawitzN20S29C0.hHi prawitzN20S29C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S29C0.highPanels = []))))))
    prawitzN20S29C0_fin

theorem prawitzN20S29C0_ok :
    checkHCellSpec [20] ⟨361, 200⟩ ⟨371, 200⟩ ⟨763729, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S29C0 = true :=
  checkHCellSpec_of_cons prawitzN20S29C0_20To39_ok

theorem prawitzN20Strip29_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip29 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip29_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip29 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip29_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S29C0] at hcell
  cases hcell with
  | head => exact prawitzN20S29C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip29_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip29 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip29_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip29 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip29_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S29C0] at hcell
  cases hcell with
  | head => exact prawitzN20S29C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S30C0_jsq :
    cellJsquareDI ⟨19, 10⟩ prawitzN20S30C0.zetaLo = some ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S30C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN20S30C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 15789460562518418⟩, ⟨false, 107059020824960321⟩), (⟨false, 16157953826314486⟩, ⟨false, 105724245737301048⟩), (⟨false, 16500667488289315⟩, ⟨false, 104424612662161699⟩), (⟨false, 16819014748268982⟩, ⟨false, 103158891060271427⟩), (⟨false, 17114342854270619⟩, ⟨false, 101925957053468097⟩), (⟨false, 17387912948286723⟩, ⟨false, 100724728824690455⟩), (⟨false, 17640929552717851⟩, ⟨false, 99554165250501497⟩), (⟨false, 17874535144198131⟩, ⟨false, 98413324879636258⟩), (⟨false, 18089813262430049⟩, ⟨false, 97301239539539995⟩), (⟨false, 18287805769642811⟩, ⟨false, 96216922941476447⟩), (⟨false, 18469475326726460⟩, ⟨false, 95159478074253369⟩), (⟨false, 18635745803105952⟩, ⟨false, 94128040729879546⟩), (⟨false, 18787493240369356⟩, ⟨false, 93121779390699720⟩), (⟨false, 18925548126259496⟩, ⟨false, 92139890744183662⟩), (⟨false, 19050697687385354⟩, ⟨false, 91181601246969775⟩), (⟨false, 19163688068313489⟩, ⟨false, 90246165535549406⟩), (⟨false, 19265234597304881⟩, ⟨false, 89332979865827219⟩), (⟨false, 19356008044439475⟩, ⟨false, 88441252223540777⟩), (⟨false, 19436636673846335⟩, ⟨false, 87570304114833643⟩), (⟨false, 19507722102609258⟩, ⟨false, 86719491406666099⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S30C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN20S30C0.lowPanels =
      [some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 21339574854331557⟩, ⟨false, 16542079022889800⟩), (⟨false, 20391380441932007⟩, ⟨false, 15182893937879586⟩), (⟨false, 19464545516425200⟩, ⟨false, 13948934512044771⟩), (⟨false, 18563348214398638⟩, ⟨false, 12827259038518910⟩), (⟨false, 17690860096842043⟩, ⟨false, 11806409371385735⟩), (⟨false, 16849181704160446⟩, ⟨false, 10876225715725102⟩), (⟨false, 16039636200524328⟩, ⟨false, 10027686114506005⟩), (⟨false, 15251240077511086⟩, ⟨false, 9252767172653534⟩), (⟨false, 14490020924934596⟩, ⟨false, 8544323061354080⟩), (⟨false, 13767246428950488⟩, ⟨false, 7895980273313860⟩), (⟨false, 13081169653661367⟩, ⟨false, 7302045963700633⟩), (⟨false, 12430084056881168⟩, ⟨false, 6757428021553898⟩), (⟨false, 11812329575276133⟩, ⟨false, 6257565280724547⟩), (⟨false, 11226297237214530⟩, ⟨false, 5798366504819940⟩), (⟨false, 10668200002305882⟩, ⟨false, 5376156973037983⟩), (⟨false, 10130176999217555⟩, ⟨false, 4987631658130215⟩), (⟨false, 9622264338378278⟩, ⟨false, 4629814128235603⟩), (⟨false, 9142505312514354⟩, ⟨false, 4300020424530828⟩), (⟨false, 8689105184844870⟩, ⟨false, 3995827269563776⟩), (⟨false, 8260413356376410⟩, ⟨false, 3715044049332941⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S30C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN20S30C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨723, 1024⟩, [⟨false, 5316093698661494⟩, ⟨false, 4468794405545710⟩, ⟨false, 3768323702207652⟩, ⟨false, 3187381747395509⟩, ⟨false, 2704047121659143⟩, ⟨false, 2300666404487581⟩, ⟨false, 1962981745858009⟩, ⟨false, 1679443889363100⟩, ⟨false, 1440669978724541⟩, ⟨false, 1239014620377291⟩, ⟨false, 1068229720607048⟩, ⟨false, 923194054144088⟩, ⟨false, 799697724913365⟩, ⟨false, 694269933983616⟩, ⟨false, 604040993031222⟩, ⟨false, 526631481254011⟩, ⟨false, 460062968118366⟩, ⟨false, 402685912317088⟩, ⟨false, 353121274793206⟩, ⟨false, 310213109133659⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S30C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN20S30C0.highPanels =
      [some ⟨⟨723, 1024⟩, ⟨1023, 1024⟩, [⟨false, 27942494807172018⟩, ⟨false, 27354935522168538⟩, ⟨false, 26799889132730629⟩, ⟨false, 26274579515566302⟩, ⟨false, 25776162712144019⟩, ⟨false, 25302835008845442⟩, ⟨false, 24853017473329582⟩, ⟨false, 24425244491494299⟩, ⟨false, 24018155016183758⟩, ⟨false, 23630484524239324⟩, ⟨false, 23261057622717078⟩, ⟨false, 22908781250149445⟩, ⟨false, 22572638423344015⟩, ⟨false, 22251682484428247⟩, ⟨false, 21945031806699347⟩, ⟨false, 21651864921356120⟩, ⟨false, 21371416030403381⟩, ⟨false, 21102970873955955⟩, ⟨false, 20845862922852792⟩, ⟨false, 20599469869944189⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S30C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ ⟨19, 10⟩ ⟨94209, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S30C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 15789460562518418⟩, ⟨false, 107059020824960321⟩), (⟨false, 16157953826314486⟩, ⟨false, 105724245737301048⟩), (⟨false, 16500667488289315⟩, ⟨false, 104424612662161699⟩), (⟨false, 16819014748268982⟩, ⟨false, 103158891060271427⟩), (⟨false, 17114342854270619⟩, ⟨false, 101925957053468097⟩), (⟨false, 17387912948286723⟩, ⟨false, 100724728824690455⟩), (⟨false, 17640929552717851⟩, ⟨false, 99554165250501497⟩), (⟨false, 17874535144198131⟩, ⟨false, 98413324879636258⟩), (⟨false, 18089813262430049⟩, ⟨false, 97301239539539995⟩), (⟨false, 18287805769642811⟩, ⟨false, 96216922941476447⟩), (⟨false, 18469475326726460⟩, ⟨false, 95159478074253369⟩), (⟨false, 18635745803105952⟩, ⟨false, 94128040729879546⟩), (⟨false, 18787493240369356⟩, ⟨false, 93121779390699720⟩), (⟨false, 18925548126259496⟩, ⟨false, 92139890744183662⟩), (⟨false, 19050697687385354⟩, ⟨false, 91181601246969775⟩), (⟨false, 19163688068313489⟩, ⟨false, 90246165535549406⟩), (⟨false, 19265234597304881⟩, ⟨false, 89332979865827219⟩), (⟨false, 19356008044439475⟩, ⟨false, 88441252223540777⟩), (⟨false, 19436636673846335⟩, ⟨false, 87570304114833643⟩), (⟨false, 19507722102609258⟩, ⟨false, 86719491406666099⟩)]⟩,
      some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 21339574854331557⟩, ⟨false, 16542079022889800⟩), (⟨false, 20391380441932007⟩, ⟨false, 15182893937879586⟩), (⟨false, 19464545516425200⟩, ⟨false, 13948934512044771⟩), (⟨false, 18563348214398638⟩, ⟨false, 12827259038518910⟩), (⟨false, 17690860096842043⟩, ⟨false, 11806409371385735⟩), (⟨false, 16849181704160446⟩, ⟨false, 10876225715725102⟩), (⟨false, 16039636200524328⟩, ⟨false, 10027686114506005⟩), (⟨false, 15251240077511086⟩, ⟨false, 9252767172653534⟩), (⟨false, 14490020924934596⟩, ⟨false, 8544323061354080⟩), (⟨false, 13767246428950488⟩, ⟨false, 7895980273313860⟩), (⟨false, 13081169653661367⟩, ⟨false, 7302045963700633⟩), (⟨false, 12430084056881168⟩, ⟨false, 6757428021553898⟩), (⟨false, 11812329575276133⟩, ⟨false, 6257565280724547⟩), (⟨false, 11226297237214530⟩, ⟨false, 5798366504819940⟩), (⟨false, 10668200002305882⟩, ⟨false, 5376156973037983⟩), (⟨false, 10130176999217555⟩, ⟨false, 4987631658130215⟩), (⟨false, 9622264338378278⟩, ⟨false, 4629814128235603⟩), (⟨false, 9142505312514354⟩, ⟨false, 4300020424530828⟩), (⟨false, 8689105184844870⟩, ⟨false, 3995827269563776⟩), (⟨false, 8260413356376410⟩, ⟨false, 3715044049332941⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨723, 1024⟩, [⟨false, 5316093698661494⟩, ⟨false, 4468794405545710⟩, ⟨false, 3768323702207652⟩, ⟨false, 3187381747395509⟩, ⟨false, 2704047121659143⟩, ⟨false, 2300666404487581⟩, ⟨false, 1962981745858009⟩, ⟨false, 1679443889363100⟩, ⟨false, 1440669978724541⟩, ⟨false, 1239014620377291⟩, ⟨false, 1068229720607048⟩, ⟨false, 923194054144088⟩, ⟨false, 799697724913365⟩, ⟨false, 694269933983616⟩, ⟨false, 604040993031222⟩, ⟨false, 526631481254011⟩, ⟨false, 460062968118366⟩, ⟨false, 402685912317088⟩, ⟨false, 353121274793206⟩, ⟨false, 310213109133659⟩]⟩,
      some ⟨⟨723, 1024⟩, ⟨1023, 1024⟩, [⟨false, 27942494807172018⟩, ⟨false, 27354935522168538⟩, ⟨false, 26799889132730629⟩, ⟨false, 26274579515566302⟩, ⟨false, 25776162712144019⟩, ⟨false, 25302835008845442⟩, ⟨false, 24853017473329582⟩, ⟨false, 24425244491494299⟩, ⟨false, 24018155016183758⟩, ⟨false, 23630484524239324⟩, ⟨false, 23261057622717078⟩, ⟨false, 22908781250149445⟩, ⟨false, 22572638423344015⟩, ⟨false, 22251682484428247⟩, ⟨false, 21945031806699347⟩, ⟨false, 21651864921356120⟩, ⟨false, 21371416030403381⟩, ⟨false, 21102970873955955⟩, ⟨false, 20845862922852792⟩, ⟨false, 20599469869944189⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S30C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨371, 200⟩ ⟨19, 10⟩ ⟨94209, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S30C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S30C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN20S30C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S30C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN20S30C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S30C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S30C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN20S30C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S30C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN20S30C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S30C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨19, 10⟩ prawitzN20S30C0.hHi prawitzN20S30C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S30C0.highPanels = []))))))
    prawitzN20S30C0_fin

theorem prawitzN20S30C0_ok :
    checkHCellSpec [20] ⟨371, 200⟩ ⟨19, 10⟩ ⟨94209, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S30C0 = true :=
  checkHCellSpec_of_cons prawitzN20S30C0_20To39_ok

theorem prawitzN20Strip30_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip30 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip30_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip30 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip30_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S30C0] at hcell
  cases hcell with
  | head => exact prawitzN20S30C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip30_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip30 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip30_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip30 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip30_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S30C0] at hcell
  cases hcell with
  | head => exact prawitzN20S30C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
