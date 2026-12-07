module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN10To14

/-!
# Kernel Verification Slice `PrawitzN10To14Checks00` for n = 10..14 on [71/50, 15/8]

Verifies strips `prawitzN10To14Strip00` through `prawitzN10To14Strip05` (`6` cells,
`653` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN10To14S00C0_jsq :
    cellJsquareDI ⟨57, 40⟩ prawitzN10To14S00C0.zetaLo = some ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S00C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2697, 81920⟩, [(⟨false, 165544816659688⟩, ⟨false, 35767252799499671⟩), (⟨false, 181739981276401⟩, ⟨false, 35723103911469922⟩), (⟨false, 197870828801122⟩, ⟨false, 35679050981211519⟩), (⟨false, 213937609445880⟩, ⟨false, 35635093760040561⟩), (⟨false, 229940572476622⟩, ⟨false, 35591231999974734⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S00C0.lowPanels =
      [some ⟨⟨2697, 81920⟩, ⟨203, 2048⟩, [(⟨false, 3327771984980934⟩, ⟨false, 61245004389263696⟩), (⟨false, 3589195581295633⟩, ⟨false, 60330486957808951⟩), (⟨false, 3839415490480291⟩, ⟨false, 59433821796092166⟩), (⟨false, 4078826557139218⟩, ⟨false, 58554604821434659⟩), (⟨false, 4307810328199204⟩, ⟨false, 57692438856159371⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S00C0.lowPanels =
      [some ⟨⟨203, 2048⟩, ⟨3339, 20480⟩, [(⟨false, 8130801785667308⟩, ⟨false, 36357274772360211⟩), (⟨false, 8420696547309288⟩, ⟨false, 34371222549885914⟩), (⟨false, 8651044447174731⟩, ⟨false, 32501918950333441⟩), (⟨false, 8828208127574346⟩, ⟨false, 30742034992880389⟩), (⟨false, 8957957896425890⟩, ⟨false, 29084731113763430⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S00C0.lowPanels =
      [some ⟨⟨3339, 20480⟩, ⟨9109, 40960⟩, [(⟨false, 9086330709682554⟩, ⟨false, 16404966092329880⟩), (⟨false, 8833835549712813⟩, ⟨false, 14534741208899917⟩), (⟨false, 8521380142386934⟩, ⟨false, 12883738444699071⟩), (⟨false, 8166714529849392⟩, ⟨false, 11425553341730643⟩), (⟨false, 7784125259561475⟩, ⟨false, 10137044718485520⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_low4 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S00C0.lowPanels =
      [some ⟨⟨9109, 40960⟩, ⟨3, 10⟩, [(⟨false, 8914098657842190⟩, ⟨false, 7377583734367434⟩), (⟨false, 7871865957408160⟩, ⟨false, 5944785177944134⟩), (⟨false, 6903697547756397⟩, ⟨false, 4796653298357654⟩), (⟨false, 6020871573150622⟩, ⟨false, 3875314607798153⟩), (⟨false, 5226979675792862⟩, ⟨false, 3134931115100489⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S00C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨7829, 16384⟩, [⟨false, 3197710198922012⟩, ⟨false, 2217573772303565⟩, ⟨false, 1544926514449589⟩, ⟨false, 1080919093726291⟩, ⟨false, 759281048431802⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S00C0.highPanels =
      [some ⟨⟨7829, 16384⟩, ⟨2659, 4096⟩, [⟨false, 796664330384538⟩, ⟨false, 497813854753463⟩, ⟨false, 311800551395138⟩, ⟨false, 195766961604538⟩, ⟨false, 123222313297190⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S00C0.highPanels =
      [some ⟨⟨2659, 4096⟩, ⟨6837, 8192⟩, [⟨false, 7249895794150280⟩, ⟨false, 6097090474522833⟩, ⟨false, 5152914172232724⟩, ⟨false, 4374932516693471⟩, ⟨false, 3730197476963852⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S00C0.highPanels =
      [some ⟨⟨6837, 8192⟩, ⟨7845, 8192⟩, [⟨false, 9597461329277485⟩, ⟨false, 9215843800824515⟩, ⟨false, 8854349714676264⟩, ⟨false, 8511762431181188⟩, ⟨false, 8186943417683541⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_high4 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S00C0.highPanels =
      [some ⟨⟨7845, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1014530751455978⟩, ⟨false, 1012600470510127⟩, ⟨false, 1010676290100893⟩, ⟨false, 1008758186575840⟩, ⟨false, 1006846136379071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S00C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨71, 50⟩ ⟨57, 40⟩ ⟨435529, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S00C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2697, 81920⟩, [(⟨false, 165544816659688⟩, ⟨false, 35767252799499671⟩), (⟨false, 181739981276401⟩, ⟨false, 35723103911469922⟩), (⟨false, 197870828801122⟩, ⟨false, 35679050981211519⟩), (⟨false, 213937609445880⟩, ⟨false, 35635093760040561⟩), (⟨false, 229940572476622⟩, ⟨false, 35591231999974734⟩)]⟩,
      some ⟨⟨2697, 81920⟩, ⟨203, 2048⟩, [(⟨false, 3327771984980934⟩, ⟨false, 61245004389263696⟩), (⟨false, 3589195581295633⟩, ⟨false, 60330486957808951⟩), (⟨false, 3839415490480291⟩, ⟨false, 59433821796092166⟩), (⟨false, 4078826557139218⟩, ⟨false, 58554604821434659⟩), (⟨false, 4307810328199204⟩, ⟨false, 57692438856159371⟩)]⟩,
      some ⟨⟨203, 2048⟩, ⟨3339, 20480⟩, [(⟨false, 8130801785667308⟩, ⟨false, 36357274772360211⟩), (⟨false, 8420696547309288⟩, ⟨false, 34371222549885914⟩), (⟨false, 8651044447174731⟩, ⟨false, 32501918950333441⟩), (⟨false, 8828208127574346⟩, ⟨false, 30742034992880389⟩), (⟨false, 8957957896425890⟩, ⟨false, 29084731113763430⟩)]⟩,
      some ⟨⟨3339, 20480⟩, ⟨9109, 40960⟩, [(⟨false, 9086330709682554⟩, ⟨false, 16404966092329880⟩), (⟨false, 8833835549712813⟩, ⟨false, 14534741208899917⟩), (⟨false, 8521380142386934⟩, ⟨false, 12883738444699071⟩), (⟨false, 8166714529849392⟩, ⟨false, 11425553341730643⟩), (⟨false, 7784125259561475⟩, ⟨false, 10137044718485520⟩)]⟩,
      some ⟨⟨9109, 40960⟩, ⟨3, 10⟩, [(⟨false, 8914098657842190⟩, ⟨false, 7377583734367434⟩), (⟨false, 7871865957408160⟩, ⟨false, 5944785177944134⟩), (⟨false, 6903697547756397⟩, ⟨false, 4796653298357654⟩), (⟨false, 6020871573150622⟩, ⟨false, 3875314607798153⟩), (⟨false, 5226979675792862⟩, ⟨false, 3134931115100489⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨7829, 16384⟩, [⟨false, 3197710198922012⟩, ⟨false, 2217573772303565⟩, ⟨false, 1544926514449589⟩, ⟨false, 1080919093726291⟩, ⟨false, 759281048431802⟩]⟩,
      some ⟨⟨7829, 16384⟩, ⟨2659, 4096⟩, [⟨false, 796664330384538⟩, ⟨false, 497813854753463⟩, ⟨false, 311800551395138⟩, ⟨false, 195766961604538⟩, ⟨false, 123222313297190⟩]⟩,
      some ⟨⟨2659, 4096⟩, ⟨6837, 8192⟩, [⟨false, 7249895794150280⟩, ⟨false, 6097090474522833⟩, ⟨false, 5152914172232724⟩, ⟨false, 4374932516693471⟩, ⟨false, 3730197476963852⟩]⟩,
      some ⟨⟨6837, 8192⟩, ⟨7845, 8192⟩, [⟨false, 9597461329277485⟩, ⟨false, 9215843800824515⟩, ⟨false, 8854349714676264⟩, ⟨false, 8511762431181188⟩, ⟨false, 8186943417683541⟩]⟩,
      some ⟨⟨7845, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1014530751455978⟩, ⟨false, 1012600470510127⟩, ⟨false, 1010676290100893⟩, ⟨false, 1008758186575840⟩, ⟨false, 1006846136379071⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S00C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨71, 50⟩ ⟨57, 40⟩ ⟨435529, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S00C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S00C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_low3)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_low4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN10To14S00C0.lowPanels = []))))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_high3)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S00C0_high4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨57, 40⟩ prawitzN10To14S00C0.hHi prawitzN10To14S00C0.c ⟨⟨false, 40732811573896340⟩, ⟨false, 40732811573896341⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN10To14S00C0.highPanels = []))))))))))))
    prawitzN10To14S00C0_fin

theorem prawitzN10To14Strip00_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip00 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip00_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip00 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip00_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S00C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S00C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S01C0_jsq :
    cellJsquareDI ⟨143, 100⟩ prawitzN10To14S01C0.zetaLo = some ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S01C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 901669943495543⟩, ⟨false, 63422725755975771⟩), (⟨false, 985028916776722⟩, ⟨false, 63174398888900490⟩), (⟨false, 1067212910937314⟩, ⟨false, 62927833197995937⟩), (⟨false, 1148237005680768⟩, ⟨false, 62683013722843268⟩), (⟨false, 1228116093254077⟩, ⟨false, 62439925641578547⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S01C0.lowPanels =
      [some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 7936652682053042⟩, ⟨false, 61185015094460572⟩), (⟨false, 8376869931030247⟩, ⟨false, 59155269900948808⟩), (⟨false, 8770662020451390⟩, ⟨false, 57207509140802106⟩), (⟨false, 9121514402316966⟩, ⟨false, 55337938390456244⟩), (⟨false, 9432668930998418⟩, ⟨false, 53542935594439743⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S01C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨581, 2560⟩, [(⟨false, 12715676830908565⟩, ⟨false, 25934139793643726⟩), (⟨false, 12466397150640215⟩, ⟨false, 23277466605403116⟩), (⟨false, 12131240150782918⟩, ⟨false, 20909774416535045⟩), (⟨false, 11732961230550125⟩, ⟨false, 18797793275676960⟩), (⟨false, 11290020107847601⟩, ⟨false, 16912281833317228⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S01C0.lowPanels =
      [some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 8327758469316634⟩, ⟨false, 6612908799066426⟩), (⟨false, 7324279850483316⟩, ⟨false, 5300109101455172⟩), (⟨false, 6396630189868023⟩, ⟨false, 4253149113959316⟩), (⟨false, 5554673885117093⟩, ⟨false, 3417108310615967⟩), (⟨false, 4800971389826624⟩, ⟨false, 2748638662309785⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S01C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨11043, 20480⟩, [⟨false, 3484959584301260⟩, ⟨false, 2396543598691982⟩, ⟨false, 1657219171643876⟩, ⟨false, 1151932446343323⟩, ⟨false, 804581103154939⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S01C0.highPanels =
      [some ⟨⟨11043, 20480⟩, ⟨3, 4⟩, [⟨false, 2856327920878114⟩, ⟨false, 2115029276156171⟩, ⟨false, 1577388519868738⟩, ⟨false, 1184196400368169⟩, ⟨false, 894386168220229⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S01C0.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 15999670863368130⟩, ⟨false, 14975897894059034⟩, ⟨false, 14055568344317653⟩, ⟨false, 13226069596875771⟩, ⟨false, 12476685661148320⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S01C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨57, 40⟩ ⟨143, 100⟩ ⟨217421, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S01C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 901669943495543⟩, ⟨false, 63422725755975771⟩), (⟨false, 985028916776722⟩, ⟨false, 63174398888900490⟩), (⟨false, 1067212910937314⟩, ⟨false, 62927833197995937⟩), (⟨false, 1148237005680768⟩, ⟨false, 62683013722843268⟩), (⟨false, 1228116093254077⟩, ⟨false, 62439925641578547⟩)]⟩,
      some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 7936652682053042⟩, ⟨false, 61185015094460572⟩), (⟨false, 8376869931030247⟩, ⟨false, 59155269900948808⟩), (⟨false, 8770662020451390⟩, ⟨false, 57207509140802106⟩), (⟨false, 9121514402316966⟩, ⟨false, 55337938390456244⟩), (⟨false, 9432668930998418⟩, ⟨false, 53542935594439743⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨581, 2560⟩, [(⟨false, 12715676830908565⟩, ⟨false, 25934139793643726⟩), (⟨false, 12466397150640215⟩, ⟨false, 23277466605403116⟩), (⟨false, 12131240150782918⟩, ⟨false, 20909774416535045⟩), (⟨false, 11732961230550125⟩, ⟨false, 18797793275676960⟩), (⟨false, 11290020107847601⟩, ⟨false, 16912281833317228⟩)]⟩,
      some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 8327758469316634⟩, ⟨false, 6612908799066426⟩), (⟨false, 7324279850483316⟩, ⟨false, 5300109101455172⟩), (⟨false, 6396630189868023⟩, ⟨false, 4253149113959316⟩), (⟨false, 5554673885117093⟩, ⟨false, 3417108310615967⟩), (⟨false, 4800971389826624⟩, ⟨false, 2748638662309785⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨11043, 20480⟩, [⟨false, 3484959584301260⟩, ⟨false, 2396543598691982⟩, ⟨false, 1657219171643876⟩, ⟨false, 1151932446343323⟩, ⟨false, 804581103154939⟩]⟩,
      some ⟨⟨11043, 20480⟩, ⟨3, 4⟩, [⟨false, 2856327920878114⟩, ⟨false, 2115029276156171⟩, ⟨false, 1577388519868738⟩, ⟨false, 1184196400368169⟩, ⟨false, 894386168220229⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 15999670863368130⟩, ⟨false, 14975897894059034⟩, ⟨false, 14055568344317653⟩, ⟨false, 13226069596875771⟩, ⟨false, 12476685661148320⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S01C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨57, 40⟩ ⟨143, 100⟩ ⟨217421, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S01C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S01C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S01C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S01C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨143, 100⟩ prawitzN10To14S01C0.hHi prawitzN10To14S01C0.c ⟨⟨false, 41266575143543949⟩, ⟨false, 41266575143543950⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S01C0.highPanels = []))))))))
    prawitzN10To14S01C0_fin

theorem prawitzN10To14Strip01_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip01 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip01_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip01 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip01_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S01C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S01C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S02C0_jsq :
    cellJsquareDI ⟨287, 200⟩ prawitzN10To14S02C0.zetaLo = some ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S02C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1736043197031464⟩, ⟨false, 77856331580517642⟩), (⟨false, 1888902167423152⟩, ⟨false, 77385273917047578⟩), (⟨false, 2038291751529336⟩, ⟨false, 76919469849343855⟩), (⟨false, 2184282778463241⟩, ⟨false, 76458848847400275⟩), (⟨false, 2326944681890352⟩, ⟨false, 76003341416384790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S02C0.lowPanels =
      [some ⟨⟨2711, 35840⟩, ⟨589, 3584⟩, [(⟨false, 10307806444246273⟩, ⟨false, 56032764501438182⟩), (⟨false, 10736107273706573⟩, ⟨false, 53514654808875756⟩), (⟨false, 11094243826028323⟩, ⟨false, 51129857685653778⟩), (⟨false, 11389285203842217⟩, ⟨false, 48870384806995750⟩), (⟨false, 11627652344087276⟩, ⟨false, 46728750503838592⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S02C0.lowPanels =
      [some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 18102438557541569⟩, ⟨false, 23267270356178176⟩), (⟨false, 16790168482395761⟩, ⟨false, 20009086356033678⟩), (⟨false, 15492927747167118⟩, ⟨false, 17250899008340374⟩), (⟨false, 14240042728110976⟩, ⟨false, 14908766219673429⟩), (⟨false, 13049554735911281⟩, ⟨false, 12914016071608840⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S02C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨12073, 20480⟩, [⟨false, 3767129798307574⟩, ⟨false, 2579534168186276⟩, ⟨false, 1777037427308300⟩, ⟨false, 1231235710758025⟩, ⟨false, 857688719048850⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S02C0.highPanels =
      [some ⟨⟨12073, 20480⟩, ⟨1691, 2048⟩, [⟨false, 7418037159977695⟩, ⟨false, 6144150398559348⟩, ⟨false, 5124660198499683⟩, ⟨false, 4301200745755343⟩, ⟨false, 3630389252560066⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S02C0.highPanels =
      [some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11638994947184636⟩, ⟨false, 11208139376923079⟩, ⟨false, 10800891204571904⟩, ⟨false, 10415746220076165⟩, ⟨false, 10051468733804998⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S02C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨143, 100⟩ ⟨287, 200⟩ ⟨434157, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S02C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1736043197031464⟩, ⟨false, 77856331580517642⟩), (⟨false, 1888902167423152⟩, ⟨false, 77385273917047578⟩), (⟨false, 2038291751529336⟩, ⟨false, 76919469849343855⟩), (⟨false, 2184282778463241⟩, ⟨false, 76458848847400275⟩), (⟨false, 2326944681890352⟩, ⟨false, 76003341416384790⟩)]⟩,
      some ⟨⟨2711, 35840⟩, ⟨589, 3584⟩, [(⟨false, 10307806444246273⟩, ⟨false, 56032764501438182⟩), (⟨false, 10736107273706573⟩, ⟨false, 53514654808875756⟩), (⟨false, 11094243826028323⟩, ⟨false, 51129857685653778⟩), (⟨false, 11389285203842217⟩, ⟨false, 48870384806995750⟩), (⟨false, 11627652344087276⟩, ⟨false, 46728750503838592⟩)]⟩,
      some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 18102438557541569⟩, ⟨false, 23267270356178176⟩), (⟨false, 16790168482395761⟩, ⟨false, 20009086356033678⟩), (⟨false, 15492927747167118⟩, ⟨false, 17250899008340374⟩), (⟨false, 14240042728110976⟩, ⟨false, 14908766219673429⟩), (⟨false, 13049554735911281⟩, ⟨false, 12914016071608840⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨12073, 20480⟩, [⟨false, 3767129798307574⟩, ⟨false, 2579534168186276⟩, ⟨false, 1777037427308300⟩, ⟨false, 1231235710758025⟩, ⟨false, 857688719048850⟩]⟩,
      some ⟨⟨12073, 20480⟩, ⟨1691, 2048⟩, [⟨false, 7418037159977695⟩, ⟨false, 6144150398559348⟩, ⟨false, 5124660198499683⟩, ⟨false, 4301200745755343⟩, ⟨false, 3630389252560066⟩]⟩,
      some ⟨⟨1691, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11638994947184636⟩, ⟨false, 11208139376923079⟩, ⟨false, 10800891204571904⟩, ⟨false, 10415746220076165⟩, ⟨false, 10051468733804998⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S02C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨143, 100⟩ ⟨287, 200⟩ ⟨434157, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S02C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S02C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S02C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S02C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨287, 200⟩ prawitzN10To14S02C0.hHi prawitzN10To14S02C0.c ⟨⟨false, 41801596606661930⟩, ⟨false, 41801596606661931⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S02C0.highPanels = []))))))))
    prawitzN10To14S02C0_fin

theorem prawitzN10To14Strip02_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip02 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip02_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip02 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip02_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S02C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S02C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S03C0_jsq :
    cellJsquareDI ⟨1441, 1000⟩ prawitzN10To14S03C0.zetaLo = some ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S03C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 915567995981036⟩, ⟨false, 63422725755975771⟩), (⟨false, 1000211503463451⟩, ⟨false, 63174398888900490⟩), (⟨false, 1083661846864762⟩, ⟨false, 62927833197995937⟩), (⟨false, 1165934335277013⟩, ⟨false, 62683013722843268⟩), (⟨false, 1247044087535951⟩, ⟨false, 62439925641578547⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S03C0.lowPanels =
      [some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 8062656632482435⟩, ⟨false, 61185015094460572⟩), (⟨false, 8510063565540617⟩, ⟨false, 59155269900948808⟩), (⟨false, 8910323333612819⟩, ⟨false, 57207509140802106⟩), (⟨false, 9266973187468159⟩, ⟨false, 55337938390456244⟩), (⟨false, 9583303323551723⟩, ⟨false, 53542935594439743⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S03C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨581, 2560⟩, [(⟨false, 12910332721328479⟩, ⟨false, 25934139937719719⟩), (⟨false, 12658864213084010⟩, ⟨false, 23277466868733102⟩), (⟨false, 12320081742843933⟩, ⟨false, 20909774826750959⟩), (⟨false, 11917068077741287⟩, ⟨false, 18797793860204059⟩), (⟨false, 11468554962188940⟩, ⟨false, 16912282618784007⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S03C0.lowPanels =
      [some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 8469468045121148⟩, ⟨false, 6612908799066426⟩), (⟨false, 7451749387357199⟩, ⟨false, 5300109101455172⟩), (⟨false, 6510386893660430⟩, ⟨false, 4253149113959316⟩), (⟨false, 5655530948190717⟩, ⟨false, 3417108310615967⟩), (⟨false, 4889903575869292⟩, ⟨false, 2748638662309785⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S03C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨44057, 81920⟩, [⟨false, 3591957731942938⟩, ⟨false, 2473945115219993⟩, ⟨false, 1713055741120249⟩, ⟨false, 1192168189231711⟩, ⟨false, 833578573761766⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S03C0.highPanels =
      [some ⟨⟨44057, 81920⟩, ⟨3, 4⟩, [⟨false, 3130356809787729⟩, ⟨false, 2336188627332540⟩, ⟨false, 1755942232011484⟩, ⟨false, 1328474210688102⟩, ⟨false, 1011098860060506⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S03C0.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 16638197968261931⟩, ⟨false, 15619084410986956⟩, ⟨false, 14699878768332026⟩, ⟨false, 13868775545317230⟩, ⟨false, 13115637029441577⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S03C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨287, 200⟩ ⟨1441, 1000⟩ ⟨866673, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S03C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 915567995981036⟩, ⟨false, 63422725755975771⟩), (⟨false, 1000211503463451⟩, ⟨false, 63174398888900490⟩), (⟨false, 1083661846864762⟩, ⟨false, 62927833197995937⟩), (⟨false, 1165934335277013⟩, ⟨false, 62683013722843268⟩), (⟨false, 1247044087535951⟩, ⟨false, 62439925641578547⟩)]⟩,
      some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 8062656632482435⟩, ⟨false, 61185015094460572⟩), (⟨false, 8510063565540617⟩, ⟨false, 59155269900948808⟩), (⟨false, 8910323333612819⟩, ⟨false, 57207509140802106⟩), (⟨false, 9266973187468159⟩, ⟨false, 55337938390456244⟩), (⟨false, 9583303323551723⟩, ⟨false, 53542935594439743⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨581, 2560⟩, [(⟨false, 12910332721328479⟩, ⟨false, 25934139937719719⟩), (⟨false, 12658864213084010⟩, ⟨false, 23277466868733102⟩), (⟨false, 12320081742843933⟩, ⟨false, 20909774826750959⟩), (⟨false, 11917068077741287⟩, ⟨false, 18797793860204059⟩), (⟨false, 11468554962188940⟩, ⟨false, 16912282618784007⟩)]⟩,
      some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 8469468045121148⟩, ⟨false, 6612908799066426⟩), (⟨false, 7451749387357199⟩, ⟨false, 5300109101455172⟩), (⟨false, 6510386893660430⟩, ⟨false, 4253149113959316⟩), (⟨false, 5655530948190717⟩, ⟨false, 3417108310615967⟩), (⟨false, 4889903575869292⟩, ⟨false, 2748638662309785⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨44057, 81920⟩, [⟨false, 3591957731942938⟩, ⟨false, 2473945115219993⟩, ⟨false, 1713055741120249⟩, ⟨false, 1192168189231711⟩, ⟨false, 833578573761766⟩]⟩,
      some ⟨⟨44057, 81920⟩, ⟨3, 4⟩, [⟨false, 3130356809787729⟩, ⟨false, 2336188627332540⟩, ⟨false, 1755942232011484⟩, ⟨false, 1328474210688102⟩, ⟨false, 1011098860060506⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 16638197968261931⟩, ⟨false, 15619084410986956⟩, ⟨false, 14699878768332026⟩, ⟨false, 13868775545317230⟩, ⟨false, 13115637029441577⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S03C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨287, 200⟩ ⟨1441, 1000⟩ ⟨866673, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S03C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S03C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S03C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S03C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨1441, 1000⟩ prawitzN10To14S03C0.hHi prawitzN10To14S03C0.c ⟨⟨false, 42445410830446378⟩, ⟨false, 42445410830446379⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S03C0.highPanels = []))))))))
    prawitzN10To14S03C0_fin

theorem prawitzN10To14Strip03_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip03 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip03_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip03 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip03_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S03C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S03C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S04C0_jsq :
    cellJsquareDI ⟨1447, 1000⟩ prawitzN10To14S04C0.zetaLo = some ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S04C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1765162311136479⟩, ⟨false, 77856331580517642⟩), (⟨false, 1920587712286849⟩, ⟨false, 77385273917047578⟩), (⟨false, 2072485839710259⟩, ⟨false, 76919469849343855⟩), (⟨false, 2220928678039124⟩, ⟨false, 76458848847400275⟩), (⟨false, 2365986794225520⟩, ⟨false, 76003341416384790⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S04C0.lowPanels =
      [some ⟨⟨2711, 35840⟩, ⟨6077, 35840⟩, [(⟨false, 11315694534539561⟩, ⟨false, 58019278303887697⟩), (⟨false, 11754712283138374⟩, ⟨false, 55322706174734859⟩), (⟨false, 12115513652715099⟩, ⟨false, 52775500221148612⟩), (⟨false, 12406470863090517⟩, ⟨false, 50368228012083994⟩), (⟨false, 12635141356115357⟩, ⟨false, 48092089673393390⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S04C0.lowPanels =
      [some ⟨⟨6077, 35840⟩, ⟨3, 10⟩, [(⟨false, 17583611415273637⟩, ⟨false, 21280846244108337⟩), (⟨false, 16250162485589005⟩, ⟨false, 18201154384024325⟩), (⟨false, 14938054992117922⟩, ⟨false, 15605411055280178⟩), (⟨false, 13676025208142510⟩, ⟨false, 13411118036297209⟩), (⟨false, 12481494550460268⟩, ⟨false, 11550917283646621⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S04C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨6019, 10240⟩, [⟨false, 3907311461000095⟩, ⟨false, 2680393216621769⟩, ⟨false, 1849411169449144⟩, ⟨false, 1283122394132092⟩, ⟨false, 894903793562722⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S04C0.highPanels =
      [some ⟨⟨6019, 10240⟩, ⟨3377, 4096⟩, [⟨false, 7917597427512901⟩, ⟨false, 6587772337775058⟩, ⟨false, 5519148686538356⟩, ⟨false, 4652593638824461⟩, ⟨false, 3943968426692209⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S04C0.highPanels =
      [some ⟨⟨3377, 4096⟩, ⟨1023, 1024⟩, [⟨false, 12120638942417679⟩, ⟨false, 11699799587166923⟩, ⟨false, 11301062325200263⟩, ⟨false, 10923077637692621⟩, ⟨false, 10564673779802661⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S04C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1441, 1000⟩ ⟨1447, 1000⟩ ⟨865037, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S04C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1765162311136479⟩, ⟨false, 77856331580517642⟩), (⟨false, 1920587712286849⟩, ⟨false, 77385273917047578⟩), (⟨false, 2072485839710259⟩, ⟨false, 76919469849343855⟩), (⟨false, 2220928678039124⟩, ⟨false, 76458848847400275⟩), (⟨false, 2365986794225520⟩, ⟨false, 76003341416384790⟩)]⟩,
      some ⟨⟨2711, 35840⟩, ⟨6077, 35840⟩, [(⟨false, 11315694534539561⟩, ⟨false, 58019278303887697⟩), (⟨false, 11754712283138374⟩, ⟨false, 55322706174734859⟩), (⟨false, 12115513652715099⟩, ⟨false, 52775500221148612⟩), (⟨false, 12406470863090517⟩, ⟨false, 50368228012083994⟩), (⟨false, 12635141356115357⟩, ⟨false, 48092089673393390⟩)]⟩,
      some ⟨⟨6077, 35840⟩, ⟨3, 10⟩, [(⟨false, 17583611415273637⟩, ⟨false, 21280846244108337⟩), (⟨false, 16250162485589005⟩, ⟨false, 18201154384024325⟩), (⟨false, 14938054992117922⟩, ⟨false, 15605411055280178⟩), (⟨false, 13676025208142510⟩, ⟨false, 13411118036297209⟩), (⟨false, 12481494550460268⟩, ⟨false, 11550917283646621⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨6019, 10240⟩, [⟨false, 3907311461000095⟩, ⟨false, 2680393216621769⟩, ⟨false, 1849411169449144⟩, ⟨false, 1283122394132092⟩, ⟨false, 894903793562722⟩]⟩,
      some ⟨⟨6019, 10240⟩, ⟨3377, 4096⟩, [⟨false, 7917597427512901⟩, ⟨false, 6587772337775058⟩, ⟨false, 5519148686538356⟩, ⟨false, 4652593638824461⟩, ⟨false, 3943968426692209⟩]⟩,
      some ⟨⟨3377, 4096⟩, ⟨1023, 1024⟩, [⟨false, 12120638942417679⟩, ⟨false, 11699799587166923⟩, ⟨false, 11301062325200263⟩, ⟨false, 10923077637692621⟩, ⟨false, 10564673779802661⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S04C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨1441, 1000⟩ ⟨1447, 1000⟩ ⟨865037, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S04C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S04C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S04C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S04C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S04C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S04C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S04C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨1447, 1000⟩ prawitzN10To14S04C0.hHi prawitzN10To14S04C0.c ⟨⟨false, 43091081382528893⟩, ⟨false, 43091081382528894⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S04C0.highPanels = []))))))))
    prawitzN10To14S04C0_fin

theorem prawitzN10To14Strip04_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip04 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip04_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip04 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip04_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S04C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S04C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S05C0_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN10To14S05C0.zetaLo = some ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S05C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨227, 5120⟩, [(⟨false, 378481649423367⟩, ⟨false, 47834654133106450⟩), (⟨false, 414829517166854⟩, ⟨false, 47732772010312479⟩), (⟨false, 450912012156530⟩, ⟨false, 47631277167600621⟩), (⟨false, 486730946803800⟩, ⟨false, 47530167846339737⟩), (⟨false, 522288121522058⟩, ⟨false, 47429442296599530⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S05C0.lowPanels =
      [some ⟨⟨227, 5120⟩, ⟨3419, 30720⟩, [(⟨false, 4356557214765367⟩, ⟨false, 58267446568157408⟩), (⟨false, 4676264310579944⟩, ⟨false, 57121276314358051⟩), (⟨false, 4978392287861402⟩, ⟨false, 56002914912730246⟩), (⟨false, 5263703982561115⟩, ⟨false, 54911593140528518⟩), (⟨false, 5532929997663123⟩, ⟨false, 53846564445008740⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S05C0.lowPanels =
      [some ⟨⟨3419, 30720⟩, ⟨5663, 30720⟩, [(⟨false, 10381338727968983⟩, ⟨false, 35897465703494198⟩), (⟨false, 10610341784570167⟩, ⟨false, 33525208486757334⟩), (⟨false, 10758990129978781⟩, ⟨false, 31321891599903334⟩), (⟨false, 10838199125014974⟩, ⟨false, 29274648884523718⟩), (⟨false, 10857626654644535⟩, ⟨false, 27371650880439024⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S05C0.lowPanels =
      [some ⟨⟨5663, 30720⟩, ⟨1349, 5120⟩, [(⟨false, 11599855963820769⟩, ⟨false, 14792489671903776⟩), (⟨false, 10887398007345040⟩, ⟨false, 12680922139320465⟩), (⟨false, 10144585772780198⟩, ⟨false, 10881489498904410⟩), (⟨false, 9396303137016198⟩, ⟨false, 9346430214712557⟩), (⟨false, 8660378279865773⟩, ⟨false, 8035534829807967⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_low4 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S05C0.lowPanels =
      [some ⟨⟨1349, 5120⟩, ⟨3, 10⟩, [(⟨false, 3820311441292809⟩, ⟨false, 2411450839855869⟩), (⟨false, 3271105632208629⟩, ⟨false, 1866278300890398⟩), (⟨false, 2778756498435192⟩, ⟨false, 1444899499591727⟩), (⟨false, 2345007316809003⟩, ⟨false, 1119080782060060⟩), (⟨false, 1967998056949077⟩, ⟨false, 867055793575231⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S05C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨10023, 20480⟩, [⟨false, 3815240360311340⟩, ⟨false, 2676627247604970⟩, ⟨false, 1886287230722915⟩, ⟨false, 1334929403615310⟩, ⟨false, 948456525394850⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S05C0.highPanels =
      [some ⟨⟨10023, 20480⟩, ⟨681, 1024⟩, [⟨false, 1082708202970315⟩, ⟨false, 700353776267851⟩, ⟨false, 454274919924027⟩, ⟨false, 295487083959132⟩, ⟨false, 192750941809403⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S05C0.highPanels =
      [some ⟨⟨681, 1024⟩, ⟨28911, 32768⟩, [⟨false, 11267550594636505⟩, ⟨false, 9891720498737934⟩, ⟨false, 8727621565300714⟩, ⟨false, 7736441306071485⟩, ⟨false, 6887560252384494⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S05C0.highPanels =
      [some ⟨⟨28911, 32768⟩, ⟨1023, 1024⟩, [⟨false, 6460736318204977⟩, ⟨false, 6328716013606797⟩, ⟨false, 6200447764385759⟩, ⟨false, 6075810254097837⟩, ⟨false, 5954686376388932⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S05C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1447, 1000⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S05C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨227, 5120⟩, [(⟨false, 378481649423367⟩, ⟨false, 47834654133106450⟩), (⟨false, 414829517166854⟩, ⟨false, 47732772010312479⟩), (⟨false, 450912012156530⟩, ⟨false, 47631277167600621⟩), (⟨false, 486730946803800⟩, ⟨false, 47530167846339737⟩), (⟨false, 522288121522058⟩, ⟨false, 47429442296599530⟩)]⟩,
      some ⟨⟨227, 5120⟩, ⟨3419, 30720⟩, [(⟨false, 4356557214765367⟩, ⟨false, 58267446568157408⟩), (⟨false, 4676264310579944⟩, ⟨false, 57121276314358051⟩), (⟨false, 4978392287861402⟩, ⟨false, 56002914912730246⟩), (⟨false, 5263703982561115⟩, ⟨false, 54911593140528518⟩), (⟨false, 5532929997663123⟩, ⟨false, 53846564445008740⟩)]⟩,
      some ⟨⟨3419, 30720⟩, ⟨5663, 30720⟩, [(⟨false, 10381338727968983⟩, ⟨false, 35897465703494198⟩), (⟨false, 10610341784570167⟩, ⟨false, 33525208486757334⟩), (⟨false, 10758990129978781⟩, ⟨false, 31321891599903334⟩), (⟨false, 10838199125014974⟩, ⟨false, 29274648884523718⟩), (⟨false, 10857626654644535⟩, ⟨false, 27371650880439024⟩)]⟩,
      some ⟨⟨5663, 30720⟩, ⟨1349, 5120⟩, [(⟨false, 11599855963820769⟩, ⟨false, 14792489671903776⟩), (⟨false, 10887398007345040⟩, ⟨false, 12680922139320465⟩), (⟨false, 10144585772780198⟩, ⟨false, 10881489498904410⟩), (⟨false, 9396303137016198⟩, ⟨false, 9346430214712557⟩), (⟨false, 8660378279865773⟩, ⟨false, 8035534829807967⟩)]⟩,
      some ⟨⟨1349, 5120⟩, ⟨3, 10⟩, [(⟨false, 3820311441292809⟩, ⟨false, 2411450839855869⟩), (⟨false, 3271105632208629⟩, ⟨false, 1866278300890398⟩), (⟨false, 2778756498435192⟩, ⟨false, 1444899499591727⟩), (⟨false, 2345007316809003⟩, ⟨false, 1119080782060060⟩), (⟨false, 1967998056949077⟩, ⟨false, 867055793575231⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨10023, 20480⟩, [⟨false, 3815240360311340⟩, ⟨false, 2676627247604970⟩, ⟨false, 1886287230722915⟩, ⟨false, 1334929403615310⟩, ⟨false, 948456525394850⟩]⟩,
      some ⟨⟨10023, 20480⟩, ⟨681, 1024⟩, [⟨false, 1082708202970315⟩, ⟨false, 700353776267851⟩, ⟨false, 454274919924027⟩, ⟨false, 295487083959132⟩, ⟨false, 192750941809403⟩]⟩,
      some ⟨⟨681, 1024⟩, ⟨28911, 32768⟩, [⟨false, 11267550594636505⟩, ⟨false, 9891720498737934⟩, ⟨false, 8727621565300714⟩, ⟨false, 7736441306071485⟩, ⟨false, 6887560252384494⟩]⟩,
      some ⟨⟨28911, 32768⟩, ⟨1023, 1024⟩, [⟨false, 6460736318204977⟩, ⟨false, 6328716013606797⟩, ⟨false, 6200447764385759⟩, ⟨false, 6075810254097837⟩, ⟨false, 5954686376388932⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S05C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨1447, 1000⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S05C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S05C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_low3)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_low4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN10To14S05C0.lowPanels = []))))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S05C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨291, 200⟩ prawitzN10To14S05C0.hHi prawitzN10To14S05C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S05C0.highPanels = []))))))))))
    prawitzN10To14S05C0_fin

theorem prawitzN10To14Strip05_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip05 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip05_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip05 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip05_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S05C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S05C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
