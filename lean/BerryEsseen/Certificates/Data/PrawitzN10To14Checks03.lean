module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN10To14

/-!
# Kernel Verification Slice `PrawitzN10To14Checks03` for n = 10..14 on [71/50, 15/8]

Verifies strips `prawitzN10To14Strip23` through `prawitzN10To14Strip33` (`11` cells,
`617` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN10To14S23C0_jsq :
    cellJsquareDI ⟨67, 40⟩ prawitzN10To14S23C0.zetaLo = some ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S23C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2213223642534659⟩, ⟨false, 83227401563415217⟩), (⟨false, 2408891884930245⟩, ⟨false, 82737441375650071⟩), (⟨false, 2600257851442449⟩, ⟨false, 82252805544140203⟩), (⟨false, 2787406517360003⟩, ⟨false, 81773424412716073⟩), (⟨false, 2970421239008897⟩, ⟨false, 81299229321638991⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S23C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 27345065240600475⟩, ⟨false, 79158210519725795⟩), (⟨false, 27548932865838087⟩, ⟨false, 74316674590515671⟩), (⟨false, 27572588375357081⟩, ⟨false, 69875854214318220⟩), (⟨false, 27451643004871501⟩, ⟨false, 65795137602019871⟩), (⟨false, 27215641456565075⟩, ⟨false, 62038298752220089⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S23C0.lowPanels =
      [some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8274565228915693⟩, ⟨false, 5429925862247656⟩), (⟨false, 7443475372306939⟩, ⟨false, 4398911600175581⟩), (⟨false, 6643903199856754⟩, ⟨false, 3565577265270425⟩), (⟨false, 5892024433865009⟩, ⟨false, 2891650552277326⟩), (⟨false, 5196937593815087⟩, ⟨false, 2346340560500753⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S23C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨319, 512⟩, [⟨false, 10642443905498085⟩, ⟨false, 7861567743040759⟩, ⟨false, 5824860666711122⟩, ⟨false, 4328965602679622⟩, ⟨false, 3227118392266482⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S23C0.highPanels =
      [some ⟨⟨319, 512⟩, ⟨1023, 1024⟩, [⟨false, 25545194520834095⟩, ⟨false, 23544183350155589⟩, ⟨false, 21818478662628958⟩, ⟨false, 20320761331702997⟩, ⟨false, 19014259097949571⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S23C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨331, 200⟩ ⟨67, 40⟩ ⟨161219, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S23C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2213223642534659⟩, ⟨false, 83227401563415217⟩), (⟨false, 2408891884930245⟩, ⟨false, 82737441375650071⟩), (⟨false, 2600257851442449⟩, ⟨false, 82252805544140203⟩), (⟨false, 2787406517360003⟩, ⟨false, 81773424412716073⟩), (⟨false, 2970421239008897⟩, ⟨false, 81299229321638991⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 27345065240600475⟩, ⟨false, 79158210519725795⟩), (⟨false, 27548932865838087⟩, ⟨false, 74316674590515671⟩), (⟨false, 27572588375357081⟩, ⟨false, 69875854214318220⟩), (⟨false, 27451643004871501⟩, ⟨false, 65795137602019871⟩), (⟨false, 27215641456565075⟩, ⟨false, 62038298752220089⟩)]⟩,
      some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8274565228915693⟩, ⟨false, 5429925862247656⟩), (⟨false, 7443475372306939⟩, ⟨false, 4398911600175581⟩), (⟨false, 6643903199856754⟩, ⟨false, 3565577265270425⟩), (⟨false, 5892024433865009⟩, ⟨false, 2891650552277326⟩), (⟨false, 5196937593815087⟩, ⟨false, 2346340560500753⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨319, 512⟩, [⟨false, 10642443905498085⟩, ⟨false, 7861567743040759⟩, ⟨false, 5824860666711122⟩, ⟨false, 4328965602679622⟩, ⟨false, 3227118392266482⟩]⟩,
      some ⟨⟨319, 512⟩, ⟨1023, 1024⟩, [⟨false, 25545194520834095⟩, ⟨false, 23544183350155589⟩, ⟨false, 21818478662628958⟩, ⟨false, 20320761331702997⟩, ⟨false, 19014259097949571⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S23C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨331, 200⟩ ⟨67, 40⟩ ⟨161219, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S23C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S23C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S23C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S23C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S23C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S23C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S23C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S23C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨67, 40⟩ prawitzN10To14S23C0.hHi prawitzN10To14S23C0.c ⟨⟨false, 69041930916429981⟩, ⟨false, 69041930916429982⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S23C0.highPanels = []))))))
    prawitzN10To14S23C0_fin

theorem prawitzN10To14Strip23_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip23 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip23_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip23 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip23_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S23C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S23C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S24C0_jsq :
    cellJsquareDI ⟨339, 200⟩ prawitzN10To14S24C0.zetaLo = some ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S24C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2256198492794438⟩, ⟨false, 83227401563415217⟩), (⟨false, 2455673572274730⟩, ⟨false, 82737441375650071⟩), (⟨false, 2650763876539631⟩, ⟨false, 82252805544140203⟩), (⟨false, 2841555958782619⟩, ⟨false, 81773424412716073⟩), (⟨false, 3028134724182872⟩, ⟨false, 81299229321638991⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S24C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 27925932482464543⟩, ⟨false, 79158210519725795⟩), (⟨false, 28137670550645429⟩, ⟨false, 74316674590515671⟩), (⟨false, 28165121831264667⟩, ⟨false, 69875854214318220⟩), (⟨false, 28044608659009065⟩, ⟨false, 65795137602019871⟩), (⟨false, 27806279590580908⟩, ⟨false, 62038298752220089⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S24C0.lowPanels =
      [some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8489603418652425⟩, ⟨false, 5430072432608342⟩), (⟨false, 7642126349079706⟩, ⟨false, 4399064330280960⟩), (⟨false, 6825881075314594⟩, ⟨false, 3565733116893547⟩), (⟨false, 6057559362724010⟩, ⟨false, 2891806823061528⟩), (⟨false, 5346617901497355⟩, ⟨false, 2346494925686675⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S24C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 11118607685915449⟩, ⟨false, 8243201696703416⟩, ⟨false, 6128197282305913⟩, ⟨false, 4568535716868838⟩, ⟨false, 3415404416888672⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S24C0.highPanels =
      [some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 27216226945604253⟩, ⟨false, 25155572341719525⟩, ⟨false, 23374304711004995⟩, ⟨false, 21824809194108486⟩, ⟨false, 20469506962680152⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S24C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨67, 40⟩ ⟨339, 200⟩ ⟨801213, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S24C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2256198492794438⟩, ⟨false, 83227401563415217⟩), (⟨false, 2455673572274730⟩, ⟨false, 82737441375650071⟩), (⟨false, 2650763876539631⟩, ⟨false, 82252805544140203⟩), (⟨false, 2841555958782619⟩, ⟨false, 81773424412716073⟩), (⟨false, 3028134724182872⟩, ⟨false, 81299229321638991⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 27925932482464543⟩, ⟨false, 79158210519725795⟩), (⟨false, 28137670550645429⟩, ⟨false, 74316674590515671⟩), (⟨false, 28165121831264667⟩, ⟨false, 69875854214318220⟩), (⟨false, 28044608659009065⟩, ⟨false, 65795137602019871⟩), (⟨false, 27806279590580908⟩, ⟨false, 62038298752220089⟩)]⟩,
      some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8489603418652425⟩, ⟨false, 5430072432608342⟩), (⟨false, 7642126349079706⟩, ⟨false, 4399064330280960⟩), (⟨false, 6825881075314594⟩, ⟨false, 3565733116893547⟩), (⟨false, 6057559362724010⟩, ⟨false, 2891806823061528⟩), (⟨false, 5346617901497355⟩, ⟨false, 2346494925686675⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 11118607685915449⟩, ⟨false, 8243201696703416⟩, ⟨false, 6128197282305913⟩, ⟨false, 4568535716868838⟩, ⟨false, 3415404416888672⟩]⟩,
      some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 27216226945604253⟩, ⟨false, 25155572341719525⟩, ⟨false, 23374304711004995⟩, ⟨false, 21824809194108486⟩, ⟨false, 20469506962680152⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S24C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨67, 40⟩ ⟨339, 200⟩ ⟨801213, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S24C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S24C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S24C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S24C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S24C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S24C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S24C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S24C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨339, 200⟩ prawitzN10To14S24C0.hHi prawitzN10To14S24C0.c ⟨⟨false, 71451757122100060⟩, ⟨false, 71451757122100061⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S24C0.highPanels = []))))))
    prawitzN10To14S24C0_fin

theorem prawitzN10To14Strip24_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip24 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip24_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip24 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip24_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S24C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S24C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S25C0_jsq :
    cellJsquareDI ⟨343, 200⟩ prawitzN10To14S25C0.zetaLo = some ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S25C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S25C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 10008621273652696⟩, ⟨false, 128845520548091711⟩), (⟨false, 10677578129208525⟩, ⟨false, 126832922003274869⟩), (⟨false, 11299737879524997⟩, ⟨false, 124882522396060897⟩), (⟨false, 11877877978050308⟩, ⟨false, 122992044374492032⟩), (⟨false, 12414633106608161⟩, ⟨false, 121159203064923352⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S25C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S25C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 28974049087615047⟩, ⟨false, 41235497458810926⟩), (⟨false, 27979546000797491⟩, ⟨false, 36874395681174465⟩), (⟨false, 26861182847796527⟩, ⟨false, 33045535247921601⟩), (⟨false, 25669678634309567⟩, ⟨false, 29675007377098846⟩), (⟨false, 24442945613890186⟩, ⟨false, 26700278261277590⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S25C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S25C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨5, 8⟩, [⟨false, 12267272302842997⟩, ⟨false, 9174272532617205⟩, ⟨false, 6879798427193670⟩, ⟨false, 5173374752861682⟩, ⟨false, 3901009646471401⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S25C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S25C0.highPanels =
      [some ⟨⟨5, 8⟩, ⟨1023, 1024⟩, [⟨false, 25951196583257834⟩, ⟨false, 23920953222157692⟩, ⟨false, 22165260922178918⟩, ⟨false, 20637941065586481⟩, ⟨false, 19302608580207189⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S25C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨339, 200⟩ ⟨343, 200⟩ ⟨99547, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S25C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 10008621273652696⟩, ⟨false, 128845520548091711⟩), (⟨false, 10677578129208525⟩, ⟨false, 126832922003274869⟩), (⟨false, 11299737879524997⟩, ⟨false, 124882522396060897⟩), (⟨false, 11877877978050308⟩, ⟨false, 122992044374492032⟩), (⟨false, 12414633106608161⟩, ⟨false, 121159203064923352⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 28974049087615047⟩, ⟨false, 41235497458810926⟩), (⟨false, 27979546000797491⟩, ⟨false, 36874395681174465⟩), (⟨false, 26861182847796527⟩, ⟨false, 33045535247921601⟩), (⟨false, 25669678634309567⟩, ⟨false, 29675007377098846⟩), (⟨false, 24442945613890186⟩, ⟨false, 26700278261277590⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨5, 8⟩, [⟨false, 12267272302842997⟩, ⟨false, 9174272532617205⟩, ⟨false, 6879798427193670⟩, ⟨false, 5173374752861682⟩, ⟨false, 3901009646471401⟩]⟩,
      some ⟨⟨5, 8⟩, ⟨1023, 1024⟩, [⟨false, 25951196583257834⟩, ⟨false, 23920953222157692⟩, ⟨false, 22165260922178918⟩, ⟨false, 20637941065586481⟩, ⟨false, 19302608580207189⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S25C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨339, 200⟩ ⟨343, 200⟩ ⟨99547, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S25C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S25C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S25C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S25C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S25C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S25C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S25C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨343, 200⟩ prawitzN10To14S25C0.hHi prawitzN10To14S25C0.c ⟨⟨false, 73883381881655146⟩, ⟨false, 73883381881655147⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S25C0.highPanels = []))))))
    prawitzN10To14S25C0_fin

theorem prawitzN10To14Strip25_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip25 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip25_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip25 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip25_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S25C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S25C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S26C0_jsq :
    cellJsquareDI ⟨347, 200⟩ prawitzN10To14S26C0.zetaLo = some ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S26C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S26C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 10198408273490645⟩, ⟨false, 128845520548091711⟩), (⟨false, 10880321088767268⟩, ⟨false, 126832922003274869⟩), (⟨false, 11514573603098353⟩, ⟨false, 124882522396060897⟩), (⟨false, 12103991191987685⟩, ⟨false, 122992044374492032⟩), (⟨false, 12651254639908466⟩, ⟨false, 121159203064923352⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S26C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S26C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 29598902338594524⟩, ⟨false, 41235213195607278⟩), (⟨false, 28588836511228215⟩, ⟨false, 36874002490107359⟩), (⟨false, 27451209209250064⟩, ⟨false, 33045022482344797⟩), (⟨false, 26237875240679350⟩, ⟨false, 29674367362349379⟩), (⟨false, 24987641810945429⟩, ⟨false, 26699506340931050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S26C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S26C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 12724906070347891⟩, ⟨false, 9549523965106004⟩, ⟨false, 7184281581588818⟩, ⟨false, 5418436447135725⟩, ⟨false, 4096997796858834⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S26C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S26C0.highPanels =
      [some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 27668687046731102⟩, ⟨false, 25567965382441649⟩, ⟨false, 23748773686551342⟩, ⟨false, 22163787382950167⟩, ⟨false, 20775290448548542⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S26C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨343, 200⟩ ⟨347, 200⟩ ⟨395791, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S26C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 10198408273490645⟩, ⟨false, 128845520548091711⟩), (⟨false, 10880321088767268⟩, ⟨false, 126832922003274869⟩), (⟨false, 11514573603098353⟩, ⟨false, 124882522396060897⟩), (⟨false, 12103991191987685⟩, ⟨false, 122992044374492032⟩), (⟨false, 12651254639908466⟩, ⟨false, 121159203064923352⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 29598902338594524⟩, ⟨false, 41235213195607278⟩), (⟨false, 28588836511228215⟩, ⟨false, 36874002490107359⟩), (⟨false, 27451209209250064⟩, ⟨false, 33045022482344797⟩), (⟨false, 26237875240679350⟩, ⟨false, 29674367362349379⟩), (⟨false, 24987641810945429⟩, ⟨false, 26699506340931050⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 12724906070347891⟩, ⟨false, 9549523965106004⟩, ⟨false, 7184281581588818⟩, ⟨false, 5418436447135725⟩, ⟨false, 4096997796858834⟩]⟩,
      some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 27668687046731102⟩, ⟨false, 25567965382441649⟩, ⟨false, 23748773686551342⟩, ⟨false, 22163787382950167⟩, ⟨false, 20775290448548542⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S26C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨343, 200⟩ ⟨347, 200⟩ ⟨395791, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S26C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S26C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S26C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S26C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S26C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S26C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S26C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨347, 200⟩ prawitzN10To14S26C0.hHi prawitzN10To14S26C0.c ⟨⟨false, 76336948423878832⟩, ⟨false, 76336948423878833⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S26C0.highPanels = []))))))
    prawitzN10To14S26C0_fin

theorem prawitzN10To14Strip26_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip26 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip26_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip26 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip26_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S26C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S26C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S27C0_jsq :
    cellJsquareDI ⟨351, 200⟩ prawitzN10To14S27C0.zetaLo = some ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S27C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S27C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2551, 15360⟩, [(⟨false, 14112844787551605⟩, ⟨false, 141276483815499104⟩), (⟨false, 14935594473608965⟩, ⟨false, 138579983626584978⟩), (⟨false, 15681731634070166⟩, ⟨false, 135988177364934574⟩), (⟨false, 16357146113199561⟩, ⟨false, 133496149427021430⟩), (⟨false, 16967278722637950⟩, ⟨false, 131098937660062911⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S27C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S27C0.lowPanels =
      [some ⟨⟨2551, 15360⟩, ⟨3, 10⟩, [(⟨false, 25839149995038464⟩, ⟨false, 31101020695168031⟩), (⟨false, 24792957380803746⟩, ⟨false, 27415837948470054⟩), (⟨false, 23636433234359120⟩, ⟨false, 24210510474837471⟩), (⟨false, 22418423431622361⟩, ⟨false, 21416738587116467⟩), (⟨false, 21175503422361512⟩, ⟨false, 18976717341821915⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S27C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S27C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨5, 8⟩, [⟨false, 13972104633164775⟩, ⟨false, 10572744894956312⟩, ⟨false, 8020174112098751⟩, ⟨false, 6099051660761445⟩, ⟨false, 4649787087321604⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S27C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S27C0.highPanels =
      [some ⟨⟨5, 8⟩, ⟨1023, 1024⟩, [⟨false, 26376355234879984⟩, ⟨false, 24308629880645133⟩, ⟨false, 22517448728672825⟩, ⟨false, 20956915309336207⟩, ⟨false, 19590514917971778⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S27C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨347, 200⟩ ⟨351, 200⟩ ⟨786833, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S27C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2551, 15360⟩, [(⟨false, 14112844787551605⟩, ⟨false, 141276483815499104⟩), (⟨false, 14935594473608965⟩, ⟨false, 138579983626584978⟩), (⟨false, 15681731634070166⟩, ⟨false, 135988177364934574⟩), (⟨false, 16357146113199561⟩, ⟨false, 133496149427021430⟩), (⟨false, 16967278722637950⟩, ⟨false, 131098937660062911⟩)]⟩,
      some ⟨⟨2551, 15360⟩, ⟨3, 10⟩, [(⟨false, 25839149995038464⟩, ⟨false, 31101020695168031⟩), (⟨false, 24792957380803746⟩, ⟨false, 27415837948470054⟩), (⟨false, 23636433234359120⟩, ⟨false, 24210510474837471⟩), (⟨false, 22418423431622361⟩, ⟨false, 21416738587116467⟩), (⟨false, 21175503422361512⟩, ⟨false, 18976717341821915⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨5, 8⟩, [⟨false, 13972104633164775⟩, ⟨false, 10572744894956312⟩, ⟨false, 8020174112098751⟩, ⟨false, 6099051660761445⟩, ⟨false, 4649787087321604⟩]⟩,
      some ⟨⟨5, 8⟩, ⟨1023, 1024⟩, [⟨false, 26376355234879984⟩, ⟨false, 24308629880645133⟩, ⟨false, 22517448728672825⟩, ⟨false, 20956915309336207⟩, ⟨false, 19590514917971778⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S27C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨347, 200⟩ ⟨351, 200⟩ ⟨786833, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S27C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S27C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S27C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S27C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S27C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S27C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S27C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨351, 200⟩ prawitzN10To14S27C0.hHi prawitzN10To14S27C0.c ⟨⟨false, 78812395564635993⟩, ⟨false, 78812395564635994⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S27C0.highPanels = []))))))
    prawitzN10To14S27C0_fin

theorem prawitzN10To14Strip27_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip27 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip27_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip27 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip27_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S27C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S27C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S28C0_jsq :
    cellJsquareDI ⟨71, 40⟩ prawitzN10To14S28C0.zetaLo = some ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S28C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S28C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12050586563634447⟩, ⟨false, 135260394988645785⟩), (⟨false, 12816875987817064⟩, ⟨false, 132963487619038815⟩), (⟨false, 13523079713581626⟩, ⟨false, 130744829606309925⟩), (⟨false, 14173120587751406⟩, ⟨false, 128600955060911863⟩), (⟨false, 14770748694521033⟩, ⟨false, 126528733637102187⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S28C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S28C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 28654867489925913⟩, ⟨false, 37111142716155846⟩), (⟨false, 27661581247777552⟩, ⟨false, 33026078248050700⟩), (⟨false, 26536796076828099⟩, ⟨false, 29447550301625400⟩), (⟨false, 25332403955408163⟩, ⟨false, 26305482696544438⟩), (⟨false, 24087629030837708⟩, ⟨false, 23540411258787421⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S28C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S28C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨159, 256⟩, [⟨false, 14509997895026675⟩, ⟨false, 11016681677384185⟩, ⟨false, 8383236150921524⟩, ⟨false, 6393867251127998⟩, ⟨false, 4887852457926280⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S28C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S28C0.highPanels =
      [some ⟨⟨159, 256⟩, ⟨1023, 1024⟩, [⟨false, 28065677319275776⟩, ⟨false, 25949259670312387⟩, ⟨false, 24113013483539337⟩, ⟨false, 22510714910339915⟩, ⟨false, 21105304502842399⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S28C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨351, 200⟩ ⟨71, 40⟩ ⟨782127, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S28C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12050586563634447⟩, ⟨false, 135260394988645785⟩), (⟨false, 12816875987817064⟩, ⟨false, 132963487619038815⟩), (⟨false, 13523079713581626⟩, ⟨false, 130744829606309925⟩), (⟨false, 14173120587751406⟩, ⟨false, 128600955060911863⟩), (⟨false, 14770748694521033⟩, ⟨false, 126528733637102187⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 28654867489925913⟩, ⟨false, 37111142716155846⟩), (⟨false, 27661581247777552⟩, ⟨false, 33026078248050700⟩), (⟨false, 26536796076828099⟩, ⟨false, 29447550301625400⟩), (⟨false, 25332403955408163⟩, ⟨false, 26305482696544438⟩), (⟨false, 24087629030837708⟩, ⟨false, 23540411258787421⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨159, 256⟩, [⟨false, 14509997895026675⟩, ⟨false, 11016681677384185⟩, ⟨false, 8383236150921524⟩, ⟨false, 6393867251127998⟩, ⟨false, 4887852457926280⟩]⟩,
      some ⟨⟨159, 256⟩, ⟨1023, 1024⟩, [⟨false, 28065677319275776⟩, ⟨false, 25949259670312387⟩, ⟨false, 24113013483539337⟩, ⟨false, 22510714910339915⟩, ⟨false, 21105304502842399⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S28C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨351, 200⟩ ⟨71, 40⟩ ⟨782127, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S28C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S28C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S28C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S28C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S28C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S28C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S28C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨71, 40⟩ prawitzN10To14S28C0.hHi prawitzN10To14S28C0.c ⟨⟨false, 81309864560573937⟩, ⟨false, 81309864560573939⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S28C0.highPanels = []))))))
    prawitzN10To14S28C0_fin

theorem prawitzN10To14Strip28_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip28 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip28_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip28 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip28_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S28C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S28C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S29C0_jsq :
    cellJsquareDI ⟨359, 200⟩ prawitzN10To14S29C0.zetaLo = some ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S29C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S29C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12238261314464356⟩, ⟨false, 135261908190275466⟩), (⟨false, 13017146599795487⟩, ⟨false, 132965018347479490⟩), (⟨false, 13735090688212161⟩, ⟨false, 130746198473834291⟩), (⟨false, 14396106677767120⟩, ⟨false, 128602148881025924⟩), (⟨false, 15003953838103269⟩, ⟨false, 126529853238766532⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S29C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S29C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 29304741594626191⟩, ⟨false, 37116541728958494⟩), (⟨false, 28297791608323321⟩, ⟨false, 33031740388320582⟩), (⟨false, 27155158600608493⟩, ⟨false, 29453351485900800⟩), (⟨false, 25929885320369119⟩, ⟨false, 26311305626955488⟩), (⟨false, 24662115200640581⟩, ⟨false, 23546148250836598⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S29C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S29C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨79, 128⟩, [⟨false, 15058342320796253⟩, ⟨false, 11471951410824057⟩, ⟨false, 8757676446336810⟩, ⟨false, 6699557979227081⟩, ⟨false, 5135960812061588⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S29C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S29C0.highPanels =
      [some ⟨⟨79, 128⟩, ⟨1023, 1024⟩, [⟨false, 29651669377069762⟩, ⟨false, 27470166922878323⟩, ⟨false, 25571454869356119⟩, ⟨false, 23910081629266680⟩, ⟨false, 22448778658970280⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S29C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨71, 40⟩ ⟨359, 200⟩ ⟨97183, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S29C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12238261314464356⟩, ⟨false, 135261908190275466⟩), (⟨false, 13017146599795487⟩, ⟨false, 132965018347479490⟩), (⟨false, 13735090688212161⟩, ⟨false, 130746198473834291⟩), (⟨false, 14396106677767120⟩, ⟨false, 128602148881025924⟩), (⟨false, 15003953838103269⟩, ⟨false, 126529853238766532⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 29304741594626191⟩, ⟨false, 37116541728958494⟩), (⟨false, 28297791608323321⟩, ⟨false, 33031740388320582⟩), (⟨false, 27155158600608493⟩, ⟨false, 29453351485900800⟩), (⟨false, 25929885320369119⟩, ⟨false, 26311305626955488⟩), (⟨false, 24662115200640581⟩, ⟨false, 23546148250836598⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨79, 128⟩, [⟨false, 15058342320796253⟩, ⟨false, 11471951410824057⟩, ⟨false, 8757676446336810⟩, ⟨false, 6699557979227081⟩, ⟨false, 5135960812061588⟩]⟩,
      some ⟨⟨79, 128⟩, ⟨1023, 1024⟩, [⟨false, 29651669377069762⟩, ⟨false, 27470166922878323⟩, ⟨false, 25571454869356119⟩, ⟨false, 23910081629266680⟩, ⟨false, 22448778658970280⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S29C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨71, 40⟩ ⟨359, 200⟩ ⟨97183, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S29C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S29C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S29C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S29C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S29C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S29C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S29C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S29C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S29C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S29C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S29C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨359, 200⟩ prawitzN10To14S29C0.hHi prawitzN10To14S29C0.c ⟨⟨false, 83829394295507637⟩, ⟨false, 83829394295507638⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S29C0.highPanels = []))))))
    prawitzN10To14S29C0_fin

theorem prawitzN10To14Strip29_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip29 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip29_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip29 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip29_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S29C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S29C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S30C0_jsq :
    cellJsquareDI ⟨363, 200⟩ prawitzN10To14S30C0.zetaLo = some ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S30C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S30C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11947987956126548⟩, ⟨false, 136065652479568685⟩), (⟨false, 12722080253592906⟩, ⟨false, 133819392509936420⟩), (⟨false, 13437935768495164⟩, ⟨false, 131647192865815433⟩), (⟨false, 14099260338100669⟩, ⟨false, 129545954315301268⟩), (⟨false, 14709518583371416⟩, ⟨false, 127512905084631932⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S30C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S30C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 29642519814422491⟩, ⟨false, 38649933279468693⟩), (⟨false, 28746890912357168⟩, ⟨false, 34511623909322914⟩), (⟨false, 27701656520838727⟩, ⟨false, 30873135909222130⟩), (⟨false, 26559851394466716⟩, ⟨false, 27667095625646225⟩), (⟨false, 25362171374059262⟩, ⟨false, 24836065163031177⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S30C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S30C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨2617, 4096⟩, [⟨false, 17037188765394481⟩, ⟨false, 13092816158357674⟩, ⟨false, 10082804154970845⟩, ⟨false, 7781375597317574⟩, ⟨false, 6018248605761949⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S30C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S30C0.highPanels =
      [some ⟨⟨2617, 4096⟩, ⟨1023, 1024⟩, [⟨false, 27661007061816830⟩, ⟨false, 25635555852869777⟩, ⟨false, 23860117182913652⟩, ⟨false, 22296171907138153⟩, ⟨false, 20912606091467628⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S30C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨359, 200⟩ ⟨363, 200⟩ ⟨193211, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S30C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11947987956126548⟩, ⟨false, 136065652479568685⟩), (⟨false, 12722080253592906⟩, ⟨false, 133819392509936420⟩), (⟨false, 13437935768495164⟩, ⟨false, 131647192865815433⟩), (⟨false, 14099260338100669⟩, ⟨false, 129545954315301268⟩), (⟨false, 14709518583371416⟩, ⟨false, 127512905084631932⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 29642519814422491⟩, ⟨false, 38649933279468693⟩), (⟨false, 28746890912357168⟩, ⟨false, 34511623909322914⟩), (⟨false, 27701656520838727⟩, ⟨false, 30873135909222130⟩), (⟨false, 26559851394466716⟩, ⟨false, 27667095625646225⟩), (⟨false, 25362171374059262⟩, ⟨false, 24836065163031177⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨2617, 4096⟩, [⟨false, 17037188765394481⟩, ⟨false, 13092816158357674⟩, ⟨false, 10082804154970845⟩, ⟨false, 7781375597317574⟩, ⟨false, 6018248605761949⟩]⟩,
      some ⟨⟨2617, 4096⟩, ⟨1023, 1024⟩, [⟨false, 27661007061816830⟩, ⟨false, 25635555852869777⟩, ⟨false, 23860117182913652⟩, ⟨false, 22296171907138153⟩, ⟨false, 20912606091467628⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S30C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨359, 200⟩ ⟨363, 200⟩ ⟨193211, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S30C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S30C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S30C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S30C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S30C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S30C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S30C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S30C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S30C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S30C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S30C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨363, 200⟩ prawitzN10To14S30C0.hHi prawitzN10To14S30C0.c ⟨⟨false, 86371023297960087⟩, ⟨false, 86371023297960088⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S30C0.highPanels = []))))))
    prawitzN10To14S30C0_fin

theorem prawitzN10To14Strip30_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip30 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip30_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip30 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip30_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S30C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S30C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S31C0_jsq :
    cellJsquareDI ⟨367, 200⟩ prawitzN10To14S31C0.zetaLo = some ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S31C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S31C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2551, 15360⟩, [(⟨false, 14551522283415939⟩, ⟨false, 142223247922781996⟩), (⟨false, 15420279037325103⟩, ⟨false, 139581424175810692⟩), (⟨false, 16211631063435057⟩, ⟨false, 137039046605205527⟩), (⟨false, 16931282902110401⟩, ⟨false, 134591656651178117⟩), (⟨false, 17584551079468422⟩, ⟨false, 132234705311725249⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S31C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S31C0.lowPanels =
      [some ⟨⟨2551, 15360⟩, ⟨3, 10⟩, [(⟨false, 27768598371479183⟩, ⟨false, 32488422085475416⟩), (⟨false, 26779479499297800⟩, ⟨false, 28744722084411393⟩), (⟨false, 25655669938968502⟩, ⟨false, 25475339239637549⟩), (⟨false, 24449229605401456⟩, ⟨false, 22614564437697915⟩), (⟨false, 23199856905379348⟩, ⟨false, 20106516042903188⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S31C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S31C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 17001922535571167⟩, ⟨false, 13095154770801437⟩, ⟨false, 10105116743778514⟩, ⟨false, 7812731714047861⟩, ⟨false, 6052110032181597⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S31C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S31C0.highPanels =
      [some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 29933508556167226⟩, ⟨false, 27741049305017978⟩, ⟨false, 25828997792746390⟩, ⟨false, 24153694483539159⟩, ⟨false, 22678565589819902⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S31C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨363, 200⟩ ⟨367, 200⟩ ⟨153653, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S31C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2551, 15360⟩, [(⟨false, 14551522283415939⟩, ⟨false, 142223247922781996⟩), (⟨false, 15420279037325103⟩, ⟨false, 139581424175810692⟩), (⟨false, 16211631063435057⟩, ⟨false, 137039046605205527⟩), (⟨false, 16931282902110401⟩, ⟨false, 134591656651178117⟩), (⟨false, 17584551079468422⟩, ⟨false, 132234705311725249⟩)]⟩,
      some ⟨⟨2551, 15360⟩, ⟨3, 10⟩, [(⟨false, 27768598371479183⟩, ⟨false, 32488422085475416⟩), (⟨false, 26779479499297800⟩, ⟨false, 28744722084411393⟩), (⟨false, 25655669938968502⟩, ⟨false, 25475339239637549⟩), (⟨false, 24449229605401456⟩, ⟨false, 22614564437697915⟩), (⟨false, 23199856905379348⟩, ⟨false, 20106516042903188⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨317, 512⟩, [⟨false, 17001922535571167⟩, ⟨false, 13095154770801437⟩, ⟨false, 10105116743778514⟩, ⟨false, 7812731714047861⟩, ⟨false, 6052110032181597⟩]⟩,
      some ⟨⟨317, 512⟩, ⟨1023, 1024⟩, [⟨false, 29933508556167226⟩, ⟨false, 27741049305017978⟩, ⟨false, 25828997792746390⟩, ⟨false, 24153694483539159⟩, ⟨false, 22678565589819902⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S31C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨363, 200⟩ ⟨367, 200⟩ ⟨153653, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S31C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S31C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S31C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S31C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S31C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S31C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S31C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S31C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S31C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S31C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S31C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨367, 200⟩ prawitzN10To14S31C0.hHi prawitzN10To14S31C0.c ⟨⟨false, 88934888157872598⟩, ⟨false, 88934888157872600⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S31C0.highPanels = []))))))
    prawitzN10To14S31C0_fin

theorem prawitzN10To14Strip31_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip31 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip31_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip31 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip31_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S31C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S31C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S32C0_jsq :
    cellJsquareDI ⟨371, 200⟩ prawitzN10To14S32C0.zetaLo = some ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S32C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S32C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12356811144183940⟩, ⟨false, 136065652479568685⟩), (⟨false, 13158129622480079⟩, ⟨false, 133819392509936420⟩), (⟨false, 13899280818139481⟩, ⟨false, 131647192865815433⟩), (⟨false, 14584084435249151⟩, ⟨false, 129545954315301268⟩), (⟨false, 15216112817882992⟩, ⟨false, 127512905084631932⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S32C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S32C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 30753257466709227⟩, ⟨false, 38646711388084797⟩), (⟨false, 29832697414169195⟩, ⟨false, 34507884047630179⟩), (⟨false, 28755076487255130⟩, ⟨false, 30868877003324732⟩), (⟨false, 27575476843865618⟩, ⟨false, 27662322433635122⟩), (⟨false, 26336246037205601⟩, ⟨false, 24830787656757086⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S32C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S32C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨315, 512⟩, [⟨false, 17586207643703006⟩, ⟨false, 13589549215284770⟩, ⟨false, 10519251293305362⟩, ⟨false, 8156884809534554⟩, ⟨false, 6336294312330193⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S32C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S32C0.highPanels =
      [some ⟨⟨315, 512⟩, ⟨1023, 1024⟩, [⟨false, 31579838789694504⟩, ⟨false, 29329944205160339⟩, ⟨false, 27362064415349317⟩, ⟨false, 25633892882738607⟩, ⟨false, 24108554851803490⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S32C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨367, 200⟩ ⟨371, 200⟩ ⟨763729, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S32C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 12356811144183940⟩, ⟨false, 136065652479568685⟩), (⟨false, 13158129622480079⟩, ⟨false, 133819392509936420⟩), (⟨false, 13899280818139481⟩, ⟨false, 131647192865815433⟩), (⟨false, 14584084435249151⟩, ⟨false, 129545954315301268⟩), (⟨false, 15216112817882992⟩, ⟨false, 127512905084631932⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 30753257466709227⟩, ⟨false, 38646711388084797⟩), (⟨false, 29832697414169195⟩, ⟨false, 34507884047630179⟩), (⟨false, 28755076487255130⟩, ⟨false, 30868877003324732⟩), (⟨false, 27575476843865618⟩, ⟨false, 27662322433635122⟩), (⟨false, 26336246037205601⟩, ⟨false, 24830787656757086⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨315, 512⟩, [⟨false, 17586207643703006⟩, ⟨false, 13589549215284770⟩, ⟨false, 10519251293305362⟩, ⟨false, 8156884809534554⟩, ⟨false, 6336294312330193⟩]⟩,
      some ⟨⟨315, 512⟩, ⟨1023, 1024⟩, [⟨false, 31579838789694504⟩, ⟨false, 29329944205160339⟩, ⟨false, 27362064415349317⟩, ⟨false, 25633892882738607⟩, ⟨false, 24108554851803490⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S32C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨367, 200⟩ ⟨371, 200⟩ ⟨763729, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S32C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S32C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S32C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S32C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S32C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S32C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S32C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S32C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S32C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S32C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S32C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨371, 200⟩ prawitzN10To14S32C0.hHi prawitzN10To14S32C0.c ⟨⟨false, 91520927114585246⟩, ⟨false, 91520927114585247⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S32C0.highPanels = []))))))
    prawitzN10To14S32C0_fin

theorem prawitzN10To14Strip32_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip32 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip32_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip32 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip32_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S32C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S32C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S33C0_jsq :
    cellJsquareDI ⟨15, 8⟩ prawitzN10To14S33C0.zetaLo = some ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S33C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S33C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨589, 3584⟩, [(⟨false, 14102029868724094⟩, ⟨false, 142308036182685265⟩), (⟨false, 14973769793729864⟩, ⟨false, 139778620499353035⟩), (⟨false, 15773048497176023⟩, ⟨false, 137339959854557705⟩), (⟨false, 16504911586638578⟩, ⟨false, 134987910734803347⟩), (⟨false, 17174067302276177⟩, ⟨false, 132718667187912683⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S33C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S33C0.lowPanels =
      [some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 28964766817286582⟩, ⟨false, 34779309106650019⟩), (⟨false, 28089492032563403⟩, ⟨false, 30925200342004826⟩), (⟨false, 27059722214317677⟩, ⟨false, 27542891487944507⟩), (⟨false, 25928549373302192⟩, ⟨false, 24569053672130759⟩), (⟨false, 24737096807938144⟩, ⟨false, 21949546363053622⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S33C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S33C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1305, 2048⟩, [⟨false, 19782246858292221⟩, ⟨false, 15410633071930582⟩, ⟨false, 12026541827349765⟩, ⟨false, 9402634248851030⟩, ⟨false, 7364762347819516⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S33C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S33C0.highPanels =
      [some ⟨⟨1305, 2048⟩, ⟨1023, 1024⟩, [⟨false, 29324219422202889⟩, ⟨false, 27242741731273736⟩, ⟨false, 25408815605951519⟩, ⟨false, 23787114725943575⟩, ⟨false, 22346969526172671⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S33C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨371, 200⟩ ⟨15, 8⟩ ⟨759233, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S33C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨589, 3584⟩, [(⟨false, 14102029868724094⟩, ⟨false, 142308036182685265⟩), (⟨false, 14973769793729864⟩, ⟨false, 139778620499353035⟩), (⟨false, 15773048497176023⟩, ⟨false, 137339959854557705⟩), (⟨false, 16504911586638578⟩, ⟨false, 134987910734803347⟩), (⟨false, 17174067302276177⟩, ⟨false, 132718667187912683⟩)]⟩,
      some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 28964766817286582⟩, ⟨false, 34779309106650019⟩), (⟨false, 28089492032563403⟩, ⟨false, 30925200342004826⟩), (⟨false, 27059722214317677⟩, ⟨false, 27542891487944507⟩), (⟨false, 25928549373302192⟩, ⟨false, 24569053672130759⟩), (⟨false, 24737096807938144⟩, ⟨false, 21949546363053622⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1305, 2048⟩, [⟨false, 19782246858292221⟩, ⟨false, 15410633071930582⟩, ⟨false, 12026541827349765⟩, ⟨false, 9402634248851030⟩, ⟨false, 7364762347819516⟩]⟩,
      some ⟨⟨1305, 2048⟩, ⟨1023, 1024⟩, [⟨false, 29324219422202889⟩, ⟨false, 27242741731273736⟩, ⟨false, 25408815605951519⟩, ⟨false, 23787114725943575⟩, ⟨false, 22346969526172671⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S33C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨371, 200⟩ ⟨15, 8⟩ ⟨759233, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S33C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S33C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S33C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S33C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S33C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S33C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S33C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S33C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S33C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S33C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S33C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨15, 8⟩ prawitzN10To14S33C0.hHi prawitzN10To14S33C0.c ⟨⟨false, 94129323536900650⟩, ⟨false, 94129323536900651⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S33C0.highPanels = []))))))
    prawitzN10To14S33C0_fin

theorem prawitzN10To14Strip33_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip33 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip33_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip33 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip33_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S33C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S33C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
