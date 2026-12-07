module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN20

/-!
# Kernel Verification Slice `PrawitzN20Checks10` for n = 20..39 on [6/5, 19/10]

Verifies strips `prawitzN20Strip19` through `prawitzN20Strip21` (`10` cells,
`578` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN20S19C0_jsq :
    cellJsquareDI ⟨277, 200⟩ prawitzN20S19C0.zetaLo = some ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5899, 32000⟩, [(⟨false, 18169145819457741⟩, ⟨false, 107949213022344876⟩), (⟨false, 18129778684303737⟩, ⟨false, 105803430187881122⟩), (⟨false, 18068945738974333⟩, ⟨false, 103763851152558371⟩), (⟨false, 17990215401300295⟩, ⟨false, 101823212108644732⟩), (⟨false, 17896679660517748⟩, ⟨false, 99974836759434004⟩), (⟨false, 17791049665805122⟩, ⟨false, 98212577910528388⟩), (⟨false, 17675622280921189⟩, ⟨false, 96530770294743224⟩), (⟨false, 17552376581892162⟩, ⟨false, 94924195521597414⟩), (⟨false, 17423028013957560⟩, ⟨false, 93388040165137102⟩), (⟨false, 17289049778314261⟩, ⟨false, 91917860885696292⟩), (⟨false, 17151703948906543⟩, ⟨false, 90509676697490563⟩), (⟨false, 17012068747751661⟩, ⟨false, 89159923555729260⟩), (⟨false, 16871062441314683⟩, ⟨false, 87864757399889866⟩), (⟨false, 16729464265821994⟩, ⟨false, 86620925467939068⟩), (⟨false, 16587932741128838⟩, ⟨false, 85425413461825017⟩), (⟨false, 16447035035965981⟩, ⟨false, 84275431652413717⟩), (⟨false, 16307269246021593⟩, ⟨false, 83168377458417882⟩), (⟨false, 16168978076142791⟩, ⟨false, 82101839078556941⟩), (⟨false, 16032478585617401⟩, ⟨false, 81073573912686421⟩), (⟨false, 15898029372727103⟩, ⟨false, 80081494977646208⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C0.lowPanels =
      [some ⟨⟨5899, 32000⟩, ⟨13, 50⟩, [(⟨false, 3979745192738549⟩, ⟨false, 2296106700004172⟩), (⟨false, 3567949657239978⟩, ⟨false, 1959925113253474⟩), (⟨false, 3196628106967071⟩, ⟨false, 1674770517101714⟩), (⟨false, 2862629460513435⟩, ⟨false, 1432623413695466⟩), (⟨false, 2562807075304088⟩, ⟨false, 1226767449073543⟩), (⟨false, 2294102603833616⟩, ⟨false, 1051570857060492⟩), (⟨false, 2053600744598529⟩, ⟨false, 902305651133979⟩), (⟨false, 1838562648276851⟩, ⟨false, 774997868125062⟩), (⟨false, 1646443858602654⟩, ⟨false, 666303383930745⟩), (⟨false, 1474901222051890⟩, ⟨false, 573404812217542⟩), (⟨false, 1319253314136852⟩, ⟨false, 493925804921251⟩), (⟨false, 1179753576095953⟩, ⟨false, 425859732605642⟩), (⟨false, 1056094331226555⟩, ⟨false, 367510261268382⟩), (⟨false, 946367167982057⟩, ⟨false, 317441782515345⟩), (⟨false, 848906599634743⟩, ⟨false, 274438014427174⟩), (⟨false, 762257125412245⟩, ⟨false, 237467385723088⟩), (⟨false, 685145131532564⟩, ⟨false, 205654058003344⟩), (⟨false, 616454849860001⟩, ⟨false, 178253639682568⟩), (⟨false, 555207730989837⟩, ⟨false, 154632808643613⟩), (⟨false, 500544700925804⟩, ⟨false, 134252195097876⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨923, 1024⟩, [⟨false, 5587074595215767⟩, ⟨false, 5054245307836211⟩, ⟨false, 4599298538511158⟩, ⟨false, 4207407761480295⟩, ⟨false, 3866986906444214⟩, ⟨false, 3568925036962287⟩, ⟨false, 3305694269494297⟩, ⟨false, 3072045950140785⟩, ⟨false, 2863306705364231⟩, ⟨false, 2675717684435924⟩, ⟨false, 2506210107328271⟩, ⟨false, 2352304270796631⟩, ⟨false, 2212004867956609⟩, ⟨false, 2083607636744034⟩, ⟨false, 1965685560572919⟩, ⟨false, 1856884724570686⟩, ⟨false, 1756448849622089⟩, ⟨false, 1663515183466532⟩, ⟨false, 1577322187058878⟩, ⟨false, 1497209857916794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C0.highPanels =
      [some ⟨⟨923, 1024⟩, ⟨1023, 1024⟩, [⟨false, 4322035899569761⟩, ⟨false, 4270738920256980⟩, ⟨false, 4220547845076323⟩, ⟨false, 4171439096229137⟩, ⟨false, 4123389685579984⟩, ⟨false, 4076377196863967⟩, ⟨false, 4030379768525989⟩, ⟨false, 3985376077166854⟩, ⟨false, 3941741116026148⟩, ⟨false, 3900018629368530⟩, ⟨false, 3859306249565787⟩, ⟨false, 3819583480810402⟩, ⟨false, 3780830337454216⟩, ⟨false, 3743027328958288⟩, ⟨false, 3706155445357464⟩, ⟨false, 3670196143220002⟩, ⟨false, 3635131332083422⟩, ⟨false, 3600943361348502⟩, ⟨false, 3567615007614080⟩, ⟨false, 3535129462436039⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨5899, 32000⟩, [(⟨false, 18169145819457741⟩, ⟨false, 107949213022344876⟩), (⟨false, 18129778684303737⟩, ⟨false, 105803430187881122⟩), (⟨false, 18068945738974333⟩, ⟨false, 103763851152558371⟩), (⟨false, 17990215401300295⟩, ⟨false, 101823212108644732⟩), (⟨false, 17896679660517748⟩, ⟨false, 99974836759434004⟩), (⟨false, 17791049665805122⟩, ⟨false, 98212577910528388⟩), (⟨false, 17675622280921189⟩, ⟨false, 96530770294743224⟩), (⟨false, 17552376581892162⟩, ⟨false, 94924195521597414⟩), (⟨false, 17423028013957560⟩, ⟨false, 93388040165137102⟩), (⟨false, 17289049778314261⟩, ⟨false, 91917860885696292⟩), (⟨false, 17151703948906543⟩, ⟨false, 90509676697490563⟩), (⟨false, 17012068747751661⟩, ⟨false, 89159923555729260⟩), (⟨false, 16871062441314683⟩, ⟨false, 87864757399889866⟩), (⟨false, 16729464265821994⟩, ⟨false, 86620925467939068⟩), (⟨false, 16587932741128838⟩, ⟨false, 85425413461825017⟩), (⟨false, 16447035035965981⟩, ⟨false, 84275431652413717⟩), (⟨false, 16307269246021593⟩, ⟨false, 83168377458417882⟩), (⟨false, 16168978076142791⟩, ⟨false, 82101839078556941⟩), (⟨false, 16032478585617401⟩, ⟨false, 81073573912686421⟩), (⟨false, 15898029372727103⟩, ⟨false, 80081494977646208⟩)]⟩,
      some ⟨⟨5899, 32000⟩, ⟨13, 50⟩, [(⟨false, 3979745192738549⟩, ⟨false, 2296106700004172⟩), (⟨false, 3567949657239978⟩, ⟨false, 1959925113253474⟩), (⟨false, 3196628106967071⟩, ⟨false, 1674770517101714⟩), (⟨false, 2862629460513435⟩, ⟨false, 1432623413695466⟩), (⟨false, 2562807075304088⟩, ⟨false, 1226767449073543⟩), (⟨false, 2294102603833616⟩, ⟨false, 1051570857060492⟩), (⟨false, 2053600744598529⟩, ⟨false, 902305651133979⟩), (⟨false, 1838562648276851⟩, ⟨false, 774997868125062⟩), (⟨false, 1646443858602654⟩, ⟨false, 666303383930745⟩), (⟨false, 1474901222051890⟩, ⟨false, 573404812217542⟩), (⟨false, 1319253314136852⟩, ⟨false, 493925804921251⟩), (⟨false, 1179753576095953⟩, ⟨false, 425859732605642⟩), (⟨false, 1056094331226555⟩, ⟨false, 367510261268382⟩), (⟨false, 946367167982057⟩, ⟨false, 317441782515345⟩), (⟨false, 848906599634743⟩, ⟨false, 274438014427174⟩), (⟨false, 762257125412245⟩, ⟨false, 237467385723088⟩), (⟨false, 685145131532564⟩, ⟨false, 205654058003344⟩), (⟨false, 616454849860001⟩, ⟨false, 178253639682568⟩), (⟨false, 555207730989837⟩, ⟨false, 154632808643613⟩), (⟨false, 500544700925804⟩, ⟨false, 134252195097876⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨923, 1024⟩, [⟨false, 5587074595215767⟩, ⟨false, 5054245307836211⟩, ⟨false, 4599298538511158⟩, ⟨false, 4207407761480295⟩, ⟨false, 3866986906444214⟩, ⟨false, 3568925036962287⟩, ⟨false, 3305694269494297⟩, ⟨false, 3072045950140785⟩, ⟨false, 2863306705364231⟩, ⟨false, 2675717684435924⟩, ⟨false, 2506210107328271⟩, ⟨false, 2352304270796631⟩, ⟨false, 2212004867956609⟩, ⟨false, 2083607636744034⟩, ⟨false, 1965685560572919⟩, ⟨false, 1856884724570686⟩, ⟨false, 1756448849622089⟩, ⟨false, 1663515183466532⟩, ⟨false, 1577322187058878⟩, ⟨false, 1497209857916794⟩]⟩,
      some ⟨⟨923, 1024⟩, ⟨1023, 1024⟩, [⟨false, 4322035899569761⟩, ⟨false, 4270738920256980⟩, ⟨false, 4220547845076323⟩, ⟨false, 4171439096229137⟩, ⟨false, 4123389685579984⟩, ⟨false, 4076377196863967⟩, ⟨false, 4030379768525989⟩, ⟨false, 3985376077166854⟩, ⟨false, 3941741116026148⟩, ⟨false, 3900018629368530⟩, ⟨false, 3859306249565787⟩, ⟨false, 3819583480810402⟩, ⟨false, 3780830337454216⟩, ⟨false, 3743027328958288⟩, ⟨false, 3706155445357464⟩, ⟨false, 3670196143220002⟩, ⟨false, 3635131332083422⟩, ⟨false, 3600943361348502⟩, ⟨false, 3567615007614080⟩, ⟨false, 3535129462436039⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S19C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S19C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S19C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S19C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S19C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S19C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S19C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C0.hHi prawitzN20S19C0.c ⟨⟨false, 36509780959567818⟩, ⟨false, 36509780959567819⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S19C0.highPanels = []))))))
    prawitzN20S19C0_fin

theorem prawitzN20S19C0_ok :
    checkHCellSpec [20] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C0 = true :=
  checkHCellSpec_of_cons prawitzN20S19C0_20To39_ok

private theorem prawitzN20S19C1_jsq :
    cellJsquareDI ⟨277, 200⟩ prawitzN20S19C1.zetaLo = some ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11191, 89600⟩, [(⟨false, 9060665251621086⟩, ⟨false, 98836080956268364⟩), (⟨false, 9257086762728142⟩, ⟨false, 97554755921701704⟩), (⟨false, 9438432932704149⟩, ⟨false, 96308616561116694⟩), (⟨false, 9605599570752982⟩, ⟨false, 95096553704145612⟩), (⟨false, 9759436930650396⟩, ⟨false, 93917265284317981⟩), (⟨false, 9900747582976807⟩, ⟨false, 92769618856758440⟩), (⟨false, 10030280306890883⟩, ⟨false, 91652526382628032⟩), (⟨false, 10148747495528533⟩, ⟨false, 90564942576931991⟩), (⟨false, 10256821698724086⟩, ⟨false, 89505860376991373⟩), (⟨false, 10355137785836531⟩, ⟨false, 88474312737777234⟩), (⟨false, 10444298069326052⟩, ⟨false, 87469520622078033⟩), (⟨false, 10524874897224892⟩, ⟨false, 86490447775312956⟩), (⟨false, 10597394090631428⟩, ⟨false, 85536232099227549⟩), (⟨false, 10662359301496342⟩, ⟨false, 84606045990792210⟩), (⟨false, 10720245697618217⟩, ⟨false, 83699094330897222⟩), (⟨false, 10771501517182425⟩, ⟨false, 82814610675818865⟩), (⟨false, 10816549539899845⟩, ⟨false, 81951857241662834⟩), (⟨false, 10855788479175485⟩, ⟨false, 81110124584390988⟩), (⟨false, 10889594299503438⟩, ⟨false, 80288729852731461⟩), (⟨false, 10918321463062950⟩, ⟨false, 79487015708947245⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C1.lowPanels =
      [some ⟨⟨11191, 89600⟩, ⟨13, 50⟩, [(⟨false, 10984559547993009⟩, ⟨false, 14441849801121025⟩), (⟨false, 10369864248095109⟩, ⟨false, 13185719305083480⟩), (⟨false, 9785119286071365⟩, ⟨false, 12053362154370636⟩), (⟨false, 9230360898761941⟩, ⟨false, 11030862774312947⟩), (⟨false, 8705158846916710⟩, ⟨false, 10106074395065250⟩), (⟨false, 8208753441694693⟩, ⟨false, 9268370032611663⟩), (⟨false, 7740159911996918⟩, ⟨false, 8508431404244650⟩), (⟨false, 7298247402800129⟩, ⟨false, 7818069650571174⟩), (⟨false, 6881798313251544⟩, ⟨false, 7190072769839303⟩), (⟨false, 6489552439723189⟩, ⟨false, 6618075524011621⟩), (⟨false, 6120239411807442⟩, ⟨false, 6096448281693967⟩), (⟨false, 5772602141897979⟩, ⟨false, 5620201847065784⟩), (⟨false, 5445376414927970⟩, ⟨false, 5184905807887569⟩), (⟨false, 5135972380816263⟩, ⟨false, 4786618337126003⟩), (⟨false, 4845248734059244⟩, ⟨false, 4421825716204705⟩), (⟨false, 4571963562804824⟩, ⟨false, 4087390125230519⟩), (⟨false, 4314970419988972⟩, ⟨false, 3780504476510950⟩), (⟨false, 4073209362987905⟩, ⟨false, 3498653260283129⟩), (⟨false, 3845699062210320⟩, ⟨false, 3239578532411736⟩), (⟨false, 3631529817390862⟩, ⟨false, 3001250308313363⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 1363933035227657⟩, ⟨false, 1122351394555819⟩, ⟨false, 927417317634432⟩, ⟨false, 767224132410300⟩, ⟨false, 637462548560209⟩, ⟨false, 531826770498268⟩, ⟨false, 445419886742077⟩, ⟨false, 374418391863659⟩, ⟨false, 315821077794176⟩, ⟨false, 267259999879163⟩, ⟨false, 226857403689524⟩, ⟨false, 193116880372868⟩, ⟨false, 164839974210198⟩, ⟨false, 141059721224111⟩, ⟨false, 120983186584214⟩, ⟨false, 104002084221583⟩, ⟨false, 89601593716808⟩, ⟨false, 77355686557151⟩, ⟨false, 66915230270331⟩, ⟨false, 57992117443556⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C1.highPanels =
      [some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7974606864314810⟩, ⟨false, 7696777685426563⟩, ⟨false, 7435922940425676⟩, ⟨false, 7190783916749207⟩, ⟨false, 6960206474300100⟩, ⟨false, 6743131772541803⟩, ⟨false, 6538587853486272⟩, ⟨false, 6345681999510234⟩, ⟨false, 6163593792748930⟩, ⟨false, 5991568809867856⟩, ⟨false, 5828912892376281⟩, ⟨false, 5674986938389681⟩, ⟨false, 5529942206759772⟩, ⟨false, 5392782084326040⟩, ⟨false, 5262769952320774⟩, ⟨false, 5139442967368427⟩, ⟨false, 5022373591334063⟩, ⟨false, 4911166632692278⟩, ⟨false, 4805456550868648⟩, ⟨false, 4704904999281189⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S19C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨11191, 89600⟩, [(⟨false, 9060665251621086⟩, ⟨false, 98836080956268364⟩), (⟨false, 9257086762728142⟩, ⟨false, 97554755921701704⟩), (⟨false, 9438432932704149⟩, ⟨false, 96308616561116694⟩), (⟨false, 9605599570752982⟩, ⟨false, 95096553704145612⟩), (⟨false, 9759436930650396⟩, ⟨false, 93917265284317981⟩), (⟨false, 9900747582976807⟩, ⟨false, 92769618856758440⟩), (⟨false, 10030280306890883⟩, ⟨false, 91652526382628032⟩), (⟨false, 10148747495528533⟩, ⟨false, 90564942576931991⟩), (⟨false, 10256821698724086⟩, ⟨false, 89505860376991373⟩), (⟨false, 10355137785836531⟩, ⟨false, 88474312737777234⟩), (⟨false, 10444298069326052⟩, ⟨false, 87469520622078033⟩), (⟨false, 10524874897224892⟩, ⟨false, 86490447775312956⟩), (⟨false, 10597394090631428⟩, ⟨false, 85536232099227549⟩), (⟨false, 10662359301496342⟩, ⟨false, 84606045990792210⟩), (⟨false, 10720245697618217⟩, ⟨false, 83699094330897222⟩), (⟨false, 10771501517182425⟩, ⟨false, 82814610675818865⟩), (⟨false, 10816549539899845⟩, ⟨false, 81951857241662834⟩), (⟨false, 10855788479175485⟩, ⟨false, 81110124584390988⟩), (⟨false, 10889594299503438⟩, ⟨false, 80288729852731461⟩), (⟨false, 10918321463062950⟩, ⟨false, 79487015708947245⟩)]⟩,
      some ⟨⟨11191, 89600⟩, ⟨13, 50⟩, [(⟨false, 10984559547993009⟩, ⟨false, 14441849801121025⟩), (⟨false, 10369864248095109⟩, ⟨false, 13185719305083480⟩), (⟨false, 9785119286071365⟩, ⟨false, 12053362154370636⟩), (⟨false, 9230360898761941⟩, ⟨false, 11030862774312947⟩), (⟨false, 8705158846916710⟩, ⟨false, 10106074395065250⟩), (⟨false, 8208753441694693⟩, ⟨false, 9268370032611663⟩), (⟨false, 7740159911996918⟩, ⟨false, 8508431404244650⟩), (⟨false, 7298247402800129⟩, ⟨false, 7818069650571174⟩), (⟨false, 6881798313251544⟩, ⟨false, 7190072769839303⟩), (⟨false, 6489552439723189⟩, ⟨false, 6618075524011621⟩), (⟨false, 6120239411807442⟩, ⟨false, 6096448281693967⟩), (⟨false, 5772602141897979⟩, ⟨false, 5620201847065784⟩), (⟨false, 5445376414927970⟩, ⟨false, 5184905807887569⟩), (⟨false, 5135972380816263⟩, ⟨false, 4786618337126003⟩), (⟨false, 4845248734059244⟩, ⟨false, 4421825716204705⟩), (⟨false, 4571963562804824⟩, ⟨false, 4087390125230519⟩), (⟨false, 4314970419988972⟩, ⟨false, 3780504476510950⟩), (⟨false, 4073209362987905⟩, ⟨false, 3498653260283129⟩), (⟨false, 3845699062210320⟩, ⟨false, 3239578532411736⟩), (⟨false, 3631529817390862⟩, ⟨false, 3001250308313363⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 1363933035227657⟩, ⟨false, 1122351394555819⟩, ⟨false, 927417317634432⟩, ⟨false, 767224132410300⟩, ⟨false, 637462548560209⟩, ⟨false, 531826770498268⟩, ⟨false, 445419886742077⟩, ⟨false, 374418391863659⟩, ⟨false, 315821077794176⟩, ⟨false, 267259999879163⟩, ⟨false, 226857403689524⟩, ⟨false, 193116880372868⟩, ⟨false, 164839974210198⟩, ⟨false, 141059721224111⟩, ⟨false, 120983186584214⟩, ⟨false, 104002084221583⟩, ⟨false, 89601593716808⟩, ⟨false, 77355686557151⟩, ⟨false, 66915230270331⟩, ⟨false, 57992117443556⟩]⟩,
      some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7974606864314810⟩, ⟨false, 7696777685426563⟩, ⟨false, 7435922940425676⟩, ⟨false, 7190783916749207⟩, ⟨false, 6960206474300100⟩, ⟨false, 6743131772541803⟩, ⟨false, 6538587853486272⟩, ⟨false, 6345681999510234⟩, ⟨false, 6163593792748930⟩, ⟨false, 5991568809867856⟩, ⟨false, 5828912892376281⟩, ⟨false, 5674986938389681⟩, ⟨false, 5529942206759772⟩, ⟨false, 5392782084326040⟩, ⟨false, 5262769952320774⟩, ⟨false, 5139442967368427⟩, ⟨false, 5022373591334063⟩, ⟨false, 4911166632692278⟩, ⟨false, 4805456550868648⟩, ⟨false, 4704904999281189⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S19C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S19C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S19C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S19C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S19C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 0 prawitzN20S19C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S19C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val 1 prawitzN20S19C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S19C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ prawitzN20S19C1.hHi prawitzN20S19C1.c ⟨⟨false, 33069421530923953⟩, ⟨false, 33069421530923954⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S19C1.highPanels = []))))))
    prawitzN20S19C1_fin

theorem prawitzN20S19C1_ok :
    checkHCellSpec [20] ⟨273, 200⟩ ⟨277, 200⟩ ⟨11027, 12500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S19C1 = true :=
  checkHCellSpec_of_cons prawitzN20S19C1_20To39_ok

theorem prawitzN20Strip19_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip19 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip19_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip19 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip19_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S19C0, prawitzN20S19C1] at hcell
  cases hcell with
  | head => exact prawitzN20S19C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S19C1_20To39_ok
    | tail _ hcell =>
      nomatch hcell

theorem prawitzN20Strip19_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip19 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip19_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip19 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip19_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S19C0, prawitzN20S19C1] at hcell
  cases hcell with
  | head => exact prawitzN20S19C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S19C1_ok
    | tail _ hcell =>
      nomatch hcell

private theorem prawitzN20S20C0_jsq :
    cellJsquareDI ⟨281, 200⟩ prawitzN20S20C0.zetaLo = some ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 0 prawitzN20S20C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨907, 12800⟩, [(⟨false, 2527012371113806⟩, ⟨false, 69806748749784142⟩), (⟨false, 2628637060046382⟩, ⟨false, 69449241078429468⟩), (⟨false, 2728208636673145⟩, ⟨false, 69095177619672199⟩), (⟨false, 2825764210655753⟩, ⟨false, 68744518115034640⟩), (⟨false, 2921340246766038⟩, ⟨false, 68397227596587130⟩), (⟨false, 3014972575915664⟩, ⟨false, 68053274356844565⟩), (⟨false, 3106696405998567⟩, ⟨false, 67712608204457606⟩), (⟨false, 3196546332549276⟩, ⟨false, 67375190856505371⟩), (⟨false, 3284557125045916⟩, ⟨false, 67040997259127492⟩), (⟨false, 3370761543832328⟩, ⟨false, 66709982357036744⟩), (⟨false, 3455192409178142⟩, ⟨false, 66382105062308761⟩), (⟨false, 3537882502824547⟩, ⟨false, 66057328977466497⟩), (⟨false, 3618863364661204⟩, ⟨false, 65735625289016730⟩), (⟨false, 3698165885813062⟩, ⟨false, 65416961978727919⟩), (⟨false, 3775820668283882⟩, ⟨false, 65101294117334996⟩), (⟨false, 3851858342293616⟩, ⟨false, 64788587103512684⟩), (⟨false, 3926308271943207⟩, ⟨false, 64478806777504671⟩), (⟨false, 3999199223305252⟩, ⟨false, 64171919923740909⟩), (⟨false, 4070559722126587⟩, ⟨false, 63867909926039759⟩), (⟨false, 4140417796008817⟩, ⟨false, 63566727318538986⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 1 prawitzN20S20C0.lowPanels =
      [some ⟨⟨907, 12800⟩, ⟨5017, 22400⟩, [(⟨false, 17407439984161457⟩, ⟨false, 44399667349942223⟩), (⟨false, 17039653766348306⟩, ⟨false, 42307807769768034⟩), (⟨false, 16666246314735491⟩, ⟨false, 40351836134588717⟩), (⟨false, 16290625598694230⟩, ⟨false, 38520346529109330⟩), (⟨false, 15915520641377348⟩, ⟨false, 36803070296243745⟩), (⟨false, 15543098200554781⟩, ⟨false, 35190749076399038⟩), (⟨false, 15175060373203021⟩, ⟨false, 33675023347473649⟩), (⟨false, 14812726171393882⟩, ⟨false, 32248334377227757⟩), (⟨false, 14457099636473965⟩, ⟨false, 30903837719669642⟩), (⟨false, 14108926653101971⟩, ⟨false, 29635326823743926⟩), (⟨false, 13768742282744653⟩, ⟨false, 28437165506816636⟩), (⟨false, 13436910147856568⟩, ⟨false, 27304228205317828⟩), (⟨false, 13113655154842379⟩, ⟨false, 26231847053706517⟩), (⟨false, 12799090638973751⟩, ⟨false, 25215764963497530⟩), (⟨false, 12493240841747726⟩, ⟨false, 24252093978881331⟩), (⟨false, 12196059485696616⟩, ⟨false, 23337278276588070⟩), (⟨false, 11907445089138135⟩, ⟨false, 22468061256920655⟩), (⟨false, 11627253560196621⟩, ⟨false, 21641456241885865⟩), (⟨false, 11355308522598791⟩, ⟨false, 20854720356450285⟩), (⟨false, 11091409752688791⟩, ⟨false, 20105331221318254⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 2 prawitzN20S20C0.lowPanels =
      [some ⟨⟨5017, 22400⟩, ⟨13, 50⟩, [(⟨false, 1373774048311816⟩, ⟨false, 662347874398168⟩), (⟨false, 1194966504193179⟩, ⟨false, 546945310714526⟩), (⟨false, 1037563706003364⟩, ⟨false, 451809348086015⟩), (⟨false, 899465361519258⟩, ⟨false, 373354202754216⟩), (⟨false, 778655973066099⟩, ⟨false, 308632989658426⟩), (⟨false, 673239909447866⟩, ⟨false, 255223134558923⟩), (⟨false, 581461332992001⟩, ⟨false, 211132464964635⟩), (⟨false, 501713287053371⟩, ⟨false, 174722226504082⟩), (⟨false, 432539187370534⟩, ⟨false, 144643956326197⟩), (⟨false, 372629142740267⟩, ⟨false, 119787704440503⟩), (⟨false, 320812902794805⟩, ⟨false, 99239550752343⟩), (⟨false, 276050750986012⟩, ⟨false, 82246738782902⟩), (⟨false, 236057258961649⟩, ⟨false, 68189052062109⟩), (⟨false, 201104496381433⟩, ⟨false, 56555308481270⟩), (⟨false, 171412291779555⟩, ⟨false, 46924051714030⟩), (⟨false, 146176614658919⟩, ⟨false, 38947685496634⟩), (⟨false, 124718199750145⟩, ⟨false, 32339432903608⟩), (⟨false, 106462880556434⟩, ⟨false, 26862614312891⟩), (⟨false, 90925075905069⟩, ⟨false, 22321829055323⟩), (⟨false, 77693914427013⟩, ⟨false, 18555700485035⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 0 prawitzN20S20C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨185, 256⟩, [⟨false, 578790862177884⟩, ⟨false, 446441978928540⟩, ⟨false, 345214701380450⟩, ⟨false, 267553587082259⟩, ⟨false, 207805563420615⟩, ⟨false, 161720699518369⟩, ⟨false, 126090155322786⟩, ⟨false, 98481705419420⟩, ⟨false, 77045261826861⟩, ⟨false, 60369010610459⟩, ⟨false, 47372411532469⟩, ⟨false, 37201065140903⟩, ⟨false, 29251410972118⟩, ⟨false, 23033454838201⟩, ⟨false, 18161835270121⟩, ⟨false, 14338989352995⟩, ⟨false, 11334628778710⟩, ⟨false, 8970148416357⟩, ⟨false, 7098571330879⟩, ⟨false, 5623740940764⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 1 prawitzN20S20C0.highPanels =
      [some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 8032244874796085⟩, ⟨false, 7643900799603296⟩, ⟨false, 7289559819852705⟩, ⟨false, 6965048128189827⟩, ⟨false, 6666935543557388⟩, ⟨false, 6392268743646212⟩, ⟨false, 6138542008734930⟩, ⟨false, 5903631075289892⟩, ⟨false, 5685484520060771⟩, ⟨false, 5482423249510436⟩, ⟨false, 5292977223437491⟩, ⟨false, 5115855290102033⟩, ⟨false, 4949919842622899⟩, ⟨false, 4794303189594248⟩, ⟨false, 4648007232726522⟩, ⟨false, 4510213781675494⟩, ⟨false, 4380216073671065⟩, ⟨false, 4257382202792436⟩, ⟨false, 4141145676735630⟩, ⟨false, 4030997327960725⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S20C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ ⟨281, 200⟩ ⟨876583, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S20C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨907, 12800⟩, [(⟨false, 2527012371113806⟩, ⟨false, 69806748749784142⟩), (⟨false, 2628637060046382⟩, ⟨false, 69449241078429468⟩), (⟨false, 2728208636673145⟩, ⟨false, 69095177619672199⟩), (⟨false, 2825764210655753⟩, ⟨false, 68744518115034640⟩), (⟨false, 2921340246766038⟩, ⟨false, 68397227596587130⟩), (⟨false, 3014972575915664⟩, ⟨false, 68053274356844565⟩), (⟨false, 3106696405998567⟩, ⟨false, 67712608204457606⟩), (⟨false, 3196546332549276⟩, ⟨false, 67375190856505371⟩), (⟨false, 3284557125045916⟩, ⟨false, 67040997259127492⟩), (⟨false, 3370761543832328⟩, ⟨false, 66709982357036744⟩), (⟨false, 3455192409178142⟩, ⟨false, 66382105062308761⟩), (⟨false, 3537882502824547⟩, ⟨false, 66057328977466497⟩), (⟨false, 3618863364661204⟩, ⟨false, 65735625289016730⟩), (⟨false, 3698165885813062⟩, ⟨false, 65416961978727919⟩), (⟨false, 3775820668283882⟩, ⟨false, 65101294117334996⟩), (⟨false, 3851858342293616⟩, ⟨false, 64788587103512684⟩), (⟨false, 3926308271943207⟩, ⟨false, 64478806777504671⟩), (⟨false, 3999199223305252⟩, ⟨false, 64171919923740909⟩), (⟨false, 4070559722126587⟩, ⟨false, 63867909926039759⟩), (⟨false, 4140417796008817⟩, ⟨false, 63566727318538986⟩)]⟩,
      some ⟨⟨907, 12800⟩, ⟨5017, 22400⟩, [(⟨false, 17407439984161457⟩, ⟨false, 44399667349942223⟩), (⟨false, 17039653766348306⟩, ⟨false, 42307807769768034⟩), (⟨false, 16666246314735491⟩, ⟨false, 40351836134588717⟩), (⟨false, 16290625598694230⟩, ⟨false, 38520346529109330⟩), (⟨false, 15915520641377348⟩, ⟨false, 36803070296243745⟩), (⟨false, 15543098200554781⟩, ⟨false, 35190749076399038⟩), (⟨false, 15175060373203021⟩, ⟨false, 33675023347473649⟩), (⟨false, 14812726171393882⟩, ⟨false, 32248334377227757⟩), (⟨false, 14457099636473965⟩, ⟨false, 30903837719669642⟩), (⟨false, 14108926653101971⟩, ⟨false, 29635326823743926⟩), (⟨false, 13768742282744653⟩, ⟨false, 28437165506816636⟩), (⟨false, 13436910147856568⟩, ⟨false, 27304228205317828⟩), (⟨false, 13113655154842379⟩, ⟨false, 26231847053706517⟩), (⟨false, 12799090638973751⟩, ⟨false, 25215764963497530⟩), (⟨false, 12493240841747726⟩, ⟨false, 24252093978881331⟩), (⟨false, 12196059485696616⟩, ⟨false, 23337278276588070⟩), (⟨false, 11907445089138135⟩, ⟨false, 22468061256920655⟩), (⟨false, 11627253560196621⟩, ⟨false, 21641456241885865⟩), (⟨false, 11355308522598791⟩, ⟨false, 20854720356450285⟩), (⟨false, 11091409752688791⟩, ⟨false, 20105331221318254⟩)]⟩,
      some ⟨⟨5017, 22400⟩, ⟨13, 50⟩, [(⟨false, 1373774048311816⟩, ⟨false, 662347874398168⟩), (⟨false, 1194966504193179⟩, ⟨false, 546945310714526⟩), (⟨false, 1037563706003364⟩, ⟨false, 451809348086015⟩), (⟨false, 899465361519258⟩, ⟨false, 373354202754216⟩), (⟨false, 778655973066099⟩, ⟨false, 308632989658426⟩), (⟨false, 673239909447866⟩, ⟨false, 255223134558923⟩), (⟨false, 581461332992001⟩, ⟨false, 211132464964635⟩), (⟨false, 501713287053371⟩, ⟨false, 174722226504082⟩), (⟨false, 432539187370534⟩, ⟨false, 144643956326197⟩), (⟨false, 372629142740267⟩, ⟨false, 119787704440503⟩), (⟨false, 320812902794805⟩, ⟨false, 99239550752343⟩), (⟨false, 276050750986012⟩, ⟨false, 82246738782902⟩), (⟨false, 236057258961649⟩, ⟨false, 68189052062109⟩), (⟨false, 201104496381433⟩, ⟨false, 56555308481270⟩), (⟨false, 171412291779555⟩, ⟨false, 46924051714030⟩), (⟨false, 146176614658919⟩, ⟨false, 38947685496634⟩), (⟨false, 124718199750145⟩, ⟨false, 32339432903608⟩), (⟨false, 106462880556434⟩, ⟨false, 26862614312891⟩), (⟨false, 90925075905069⟩, ⟨false, 22321829055323⟩), (⟨false, 77693914427013⟩, ⟨false, 18555700485035⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨185, 256⟩, [⟨false, 578790862177884⟩, ⟨false, 446441978928540⟩, ⟨false, 345214701380450⟩, ⟨false, 267553587082259⟩, ⟨false, 207805563420615⟩, ⟨false, 161720699518369⟩, ⟨false, 126090155322786⟩, ⟨false, 98481705419420⟩, ⟨false, 77045261826861⟩, ⟨false, 60369010610459⟩, ⟨false, 47372411532469⟩, ⟨false, 37201065140903⟩, ⟨false, 29251410972118⟩, ⟨false, 23033454838201⟩, ⟨false, 18161835270121⟩, ⟨false, 14338989352995⟩, ⟨false, 11334628778710⟩, ⟨false, 8970148416357⟩, ⟨false, 7098571330879⟩, ⟨false, 5623740940764⟩]⟩,
      some ⟨⟨185, 256⟩, ⟨1023, 1024⟩, [⟨false, 8032244874796085⟩, ⟨false, 7643900799603296⟩, ⟨false, 7289559819852705⟩, ⟨false, 6965048128189827⟩, ⟨false, 6666935543557388⟩, ⟨false, 6392268743646212⟩, ⟨false, 6138542008734930⟩, ⟨false, 5903631075289892⟩, ⟨false, 5685484520060771⟩, ⟨false, 5482423249510436⟩, ⟨false, 5292977223437491⟩, ⟨false, 5115855290102033⟩, ⟨false, 4949919842622899⟩, ⟨false, 4794303189594248⟩, ⟨false, 4648007232726522⟩, ⟨false, 4510213781675494⟩, ⟨false, 4380216073671065⟩, ⟨false, 4257382202792436⟩, ⟨false, 4141145676735630⟩, ⟨false, 4030997327960725⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S20C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨277, 200⟩ ⟨281, 200⟩ ⟨876583, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S20C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S20C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 0 prawitzN20S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S20C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 1 prawitzN20S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S20C0_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 2 prawitzN20S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S20C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S20C0.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 0 prawitzN20S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S20C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val 1 prawitzN20S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S20C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ prawitzN20S20C0.hHi prawitzN20S20C0.c ⟨⟨false, 38610932674318347⟩, ⟨false, 38610932674318348⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S20C0.highPanels = []))))))
    prawitzN20S20C0_fin

theorem prawitzN20S20C0_ok :
    checkHCellSpec [20] ⟨277, 200⟩ ⟨281, 200⟩ ⟨876583, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S20C0 = true :=
  checkHCellSpec_of_cons prawitzN20S20C0_20To39_ok

theorem prawitzN20Strip20_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip20 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip20_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip20 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip20_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S20C0] at hcell
  cases hcell with
  | head => exact prawitzN20S20C0_20To39_ok
  | tail _ hcell =>
    nomatch hcell

theorem prawitzN20Strip20_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip20 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip20_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip20 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip20_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S20C0] at hcell
  cases hcell with
  | head => exact prawitzN20S20C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN20S21C0_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C0.zetaLo = some ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 14925535113814228⟩, ⟨false, 106052300887555379⟩), (⟨false, 15095797699345384⟩, ⟨false, 104313605538273625⟩), (⟨false, 15240700647627937⟩, ⟨false, 102639581614034057⟩), (⟨false, 15362560803225904⟩, ⟨false, 101027194687783182⟩), (⟨false, 15463508977931953⟩, ⟨false, 99473344573892210⟩), (⟨false, 15545498012587216⟩, ⟨false, 97975219369954199⟩), (⟨false, 15610309160498598⟩, ⟨false, 96530162334801998⟩), (⟨false, 15659580759310764⟩, ⟨false, 95135662860868026⟩), (⟨false, 15694813911409124⟩, ⟨false, 93789345062297185⟩), (⟨false, 15717383473865930⟩, ⟨false, 92488963151563325⟩), (⟨false, 15728552214329110⟩, ⟨false, 91232543441382891⟩), (⟨false, 15729479014955606⟩, ⟨false, 90017933532677971⟩), (⟨false, 15721209062000364⟩, ⟨false, 88843228475736934⟩), (⟨false, 15704706019306128⟩, ⟨false, 87706626245642754⟩), (⟨false, 15680850612405175⟩, ⟨false, 86606421193024916⟩), (⟨false, 15650447358786070⟩, ⟨false, 85540996001167593⟩), (⟨false, 15614230767277140⟩, ⟨false, 84508817719225753⟩), (⟨false, 15572871047661850⟩, ⟨false, 83508433755086632⟩), (⟨false, 15526979368500836⟩, ⟨false, 82538466687399747⟩), (⟨false, 15477112698232081⟩, ⟨false, 81597609975177404⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C0.lowPanels =
      [some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 8845680278121111⟩, ⟨false, 7246636019485378⟩), (⟨false, 8197265866755369⟩, ⟨false, 6448970197284268⟩), (⟨false, 7590636529248560⟩, ⟨false, 5745538077289842⟩), (⟨false, 7024727086569072⟩, ⟨false, 5124347600960968⟩), (⟨false, 6498038192804188⟩, ⟨false, 4575048941389869⟩), (⟨false, 6008786262633451⟩, ⟨false, 4088693907905341⟩), (⟨false, 5555016436510857⟩, ⟨false, 3657532716902482⟩), (⟨false, 5134686866968212⟩, ⟨false, 3274842039973326⟩), (⟨false, 4745730822867914⟩, ⟨false, 2934779271407330⟩), (⟨false, 4382511457735921⟩, ⟨false, 2632258808217557⟩), (⟨false, 4047511462650998⟩, ⟨false, 2362846839169018⟩), (⟨false, 3739056899984958⟩, ⟨false, 2122671721132503⟩), (⟨false, 3454983272670691⟩, ⟨false, 1908347502983360⟩), (⟨false, 3193308348607947⟩, ⟨false, 1716908556842555⟩), (⟨false, 2952215904955757⟩, ⟨false, 1545753608172712⟩), (⟨false, 2730041115365531⟩, ⟨false, 1392597731956562⟩), (⟨false, 2525257370895719⟩, ⟨false, 1255431111639760⟩), (⟨false, 2335026120419568⟩, ⟨false, 1132483548720462⟩), (⟨false, 2159561706859497⟩, ⟨false, 1022193870400472⟩), (⟨false, 1998105072172872⟩, ⟨false, 923183515999866⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 1720014965385212⟩, ⟨false, 1436054027122487⟩, ⟨false, 1204264646687945⟩, ⟨false, 1014023968245361⟩, ⟨false, 857088126453704⟩, ⟨false, 727010863123937⟩, ⟨false, 618715980993646⟩, ⟨false, 528179936557709⟩, ⟨false, 451909553059730⟩, ⟨false, 387476017117793⟩, ⟨false, 333162285912662⟩, ⟨false, 287207655459458⟩, ⟨false, 248188970647957⟩, ⟨false, 214950201319370⟩, ⟨false, 186547789849749⟩, ⟨false, 162208021158562⟩, ⟨false, 141293604859148⟩, ⟨false, 123277351534801⟩, ⟨false, 107715196698761⟩, ⟨false, 94101637780304⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C0.highPanels =
      [some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 8035951069392316⟩, ⟨false, 7757986496034449⟩, ⟨false, 7496921304547954⟩, ⟨false, 7251509118060612⟩, ⟨false, 7020606533335103⟩, ⟨false, 6803164042764365⟩, ⟨false, 6598217789232092⟩, ⟨false, 6404882075439236⟩, ⟨false, 6222342556807783⟩, ⟨false, 6049850053854586⟩, ⟨false, 5886714926052076⟩, ⟨false, 5732301954723667⟩, ⟨false, 5586485637923685⟩, ⟨false, 5448807705188033⟩, ⟨false, 5318277802071120⟩, ⟨false, 5194435151117165⟩, ⟨false, 5076853959547079⟩, ⟨false, 4965140502580839⟩, ⟨false, 4858930464571280⟩, ⟨false, 4757886514291515⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 14925535113814228⟩, ⟨false, 106052300887555379⟩), (⟨false, 15095797699345384⟩, ⟨false, 104313605538273625⟩), (⟨false, 15240700647627937⟩, ⟨false, 102639581614034057⟩), (⟨false, 15362560803225904⟩, ⟨false, 101027194687783182⟩), (⟨false, 15463508977931953⟩, ⟨false, 99473344573892210⟩), (⟨false, 15545498012587216⟩, ⟨false, 97975219369954199⟩), (⟨false, 15610309160498598⟩, ⟨false, 96530162334801998⟩), (⟨false, 15659580759310764⟩, ⟨false, 95135662860868026⟩), (⟨false, 15694813911409124⟩, ⟨false, 93789345062297185⟩), (⟨false, 15717383473865930⟩, ⟨false, 92488963151563325⟩), (⟨false, 15728552214329110⟩, ⟨false, 91232543441382891⟩), (⟨false, 15729479014955606⟩, ⟨false, 90017933532677971⟩), (⟨false, 15721209062000364⟩, ⟨false, 88843228475736934⟩), (⟨false, 15704706019306128⟩, ⟨false, 87706626245642754⟩), (⟨false, 15680850612405175⟩, ⟨false, 86606421193024916⟩), (⟨false, 15650447358786070⟩, ⟨false, 85540996001167593⟩), (⟨false, 15614230767277140⟩, ⟨false, 84508817719225753⟩), (⟨false, 15572871047661850⟩, ⟨false, 83508433755086632⟩), (⟨false, 15526979368500836⟩, ⟨false, 82538466687399747⟩), (⟨false, 15477112698232081⟩, ⟨false, 81597609975177404⟩)]⟩,
      some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 8845680278121111⟩, ⟨false, 7246636019485378⟩), (⟨false, 8197265866755369⟩, ⟨false, 6448970197284268⟩), (⟨false, 7590636529248560⟩, ⟨false, 5745538077289842⟩), (⟨false, 7024727086569072⟩, ⟨false, 5124347600960968⟩), (⟨false, 6498038192804188⟩, ⟨false, 4575048941389869⟩), (⟨false, 6008786262633451⟩, ⟨false, 4088693907905341⟩), (⟨false, 5555016436510857⟩, ⟨false, 3657532716902482⟩), (⟨false, 5134686866968212⟩, ⟨false, 3274842039973326⟩), (⟨false, 4745730822867914⟩, ⟨false, 2934779271407330⟩), (⟨false, 4382511457735921⟩, ⟨false, 2632258808217557⟩), (⟨false, 4047511462650998⟩, ⟨false, 2362846839169018⟩), (⟨false, 3739056899984958⟩, ⟨false, 2122671721132503⟩), (⟨false, 3454983272670691⟩, ⟨false, 1908347502983360⟩), (⟨false, 3193308348607947⟩, ⟨false, 1716908556842555⟩), (⟨false, 2952215904955757⟩, ⟨false, 1545753608172712⟩), (⟨false, 2730041115365531⟩, ⟨false, 1392597731956562⟩), (⟨false, 2525257370895719⟩, ⟨false, 1255431111639760⟩), (⟨false, 2335026120419568⟩, ⟨false, 1132483548720462⟩), (⟨false, 2159561706859497⟩, ⟨false, 1022193870400472⟩), (⟨false, 1998105072172872⟩, ⟨false, 923183515999866⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 1720014965385212⟩, ⟨false, 1436054027122487⟩, ⟨false, 1204264646687945⟩, ⟨false, 1014023968245361⟩, ⟨false, 857088126453704⟩, ⟨false, 727010863123937⟩, ⟨false, 618715980993646⟩, ⟨false, 528179936557709⟩, ⟨false, 451909553059730⟩, ⟨false, 387476017117793⟩, ⟨false, 333162285912662⟩, ⟨false, 287207655459458⟩, ⟨false, 248188970647957⟩, ⟨false, 214950201319370⟩, ⟨false, 186547789849749⟩, ⟨false, 162208021158562⟩, ⟨false, 141293604859148⟩, ⟨false, 123277351534801⟩, ⟨false, 107715196698761⟩, ⟨false, 94101637780304⟩]⟩,
      some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 8035951069392316⟩, ⟨false, 7757986496034449⟩, ⟨false, 7496921304547954⟩, ⟨false, 7251509118060612⟩, ⟨false, 7020606533335103⟩, ⟨false, 6803164042764365⟩, ⟨false, 6598217789232092⟩, ⟨false, 6404882075439236⟩, ⟨false, 6222342556807783⟩, ⟨false, 6049850053854586⟩, ⟨false, 5886714926052076⟩, ⟨false, 5732301954723667⟩, ⟨false, 5586485637923685⟩, ⟨false, 5448807705188033⟩, ⟨false, 5318277802071120⟩, ⟨false, 5194435151117165⟩, ⟨false, 5076853959547079⟩, ⟨false, 4965140502580839⟩, ⟨false, 4858930464571280⟩, ⟨false, 4757886514291515⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C0.hHi prawitzN20S21C0.c ⟨⟨false, 43954890353094778⟩, ⟨false, 43954890353094779⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C0.highPanels = []))))))
    prawitzN20S21C0_fin

theorem prawitzN20S21C0_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C0 = true :=
  checkHCellSpec_of_cons prawitzN20S21C0_20To39_ok

private theorem prawitzN20S21C1_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C1.zetaLo = some ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨649, 5600⟩, [(⟨false, 8392829614296663⟩, ⟨false, 96162951489153778⟩), (⟨false, 8609174835921651⟩, ⟨false, 95063516561067961⟩), (⟨false, 8812428560434632⟩, ⟨false, 93990023695813427⟩), (⟨false, 9003231023631557⟩, ⟨false, 92941763073282595⟩), (⟨false, 9182192916066914⟩, ⟨false, 91918016021750883⟩), (⟨false, 9349905186848832⟩, ⟨false, 90917985525830710⟩), (⟨false, 9506919914271778⟩, ⟨false, 89940975625939981⟩), (⟨false, 9653764242386308⟩, ⟨false, 88986313944338812⟩), (⟨false, 9790943536260086⟩, ⟨false, 88053349730784954⟩), (⟨false, 9918939701821996⟩, ⟨false, 87141452358118770⟩), (⟨false, 10038212245765291⟩, ⟨false, 86250025918064536⟩), (⟨false, 10149204340949177⟩, ⟨false, 85378603141731365⟩), (⟨false, 10252337499113077⟩, ⟨false, 84526485179267733⟩), (⟨false, 10348003153111415⟩, ⟨false, 83693120078462030⟩), (⟨false, 10436580997315030⟩, ⟨false, 82877973726894189⟩), (⟨false, 10518432957736259⟩, ⟨false, 82080530217425057⟩), (⟨false, 10593903998069277⟩, ⟨false, 81300289013265945⟩), (⟨false, 10663322889727119⟩, ⟨false, 80536765244023009⟩), (⟨false, 10727002947468819⟩, ⟨false, 79789490187525676⟩), (⟨false, 10785242732139984⟩, ⟨false, 79058010084138027⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C1.lowPanels =
      [some ⟨⟨649, 5600⟩, ⟨13, 50⟩, [(⟨false, 13920718516292483⟩, ⟨false, 18730418067589752⟩), (⟨false, 13251298462208226⟩, ⟨false, 17265715154960853⟩), (⟨false, 12608478832724191⟩, ⟨false, 15934560474062002⟩), (⟨false, 11993118120112445⟩, ⟨false, 14722696171123168⟩), (⟨false, 11405475001983634⟩, ⟨false, 13617615255747480⟩), (⟨false, 10845365126251011⟩, ⟨false, 12608321466060974⟩), (⟨false, 10312282692555071⟩, ⟨false, 11685124871406401⟩), (⟨false, 9805494332995825⟩, ⟨false, 10839467570807375⟩), (⟨false, 9324111233926744⟩, ⟨false, 10063774775064144⟩), (⟨false, 8867144199983485⟩, ⟨false, 9351327331867514⟩), (⟨false, 8433545376197429⟩, ⟨false, 8696152394273545⟩), (⟨false, 8022239561933414⟩, ⟨false, 8092929465923401⟩), (⟨false, 7629865731622804⟩, ⟨false, 7536909500167890⟩), (⟨false, 7258330626711182⟩, ⟨false, 7023845100125176⟩), (⟨false, 6906551417618548⟩, ⟨false, 6549930175324770⟩), (⟨false, 6573334690795343⟩, ⟨false, 6111747668415727⟩), (⟨false, 6257572211632568⟩, ⟨false, 5706224181065039⟩), (⟨false, 5958233474481154⟩, ⟨false, 5330590508767584⟩), (⟨false, 5674359082649695⟩, ⟨false, 4982347245722400⟩), (⟨false, 5405054838696651⟩, ⟨false, 4659234748077148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3199, 4096⟩, [⟨false, 1074514414571105⟩, ⟨false, 859438854711676⟩, ⟨false, 689802699169362⟩, ⟨false, 555473790234841⟩, ⟨false, 448705437211196⟩, ⟨false, 363542550091735⟩, ⟨false, 295384434133123⟩, ⟨false, 240660395535974⟩, ⟨false, 196587317938733⟩, ⟨false, 160987304997761⟩, ⟨false, 132149683273043⟩, ⟨false, 108726002868292⟩, ⟨false, 89649745929426⟩, ⟨false, 74057893501331⟩, ⟨false, 61291769737679⟩, ⟨false, 50826795442925⟩, ⟨false, 42227576852608⟩, ⟨false, 35145315743053⟩, ⟨false, 29289792758289⟩, ⟨false, 24443253844357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C1.highPanels =
      [some ⟨⟨3199, 4096⟩, ⟨1023, 1024⟩, [⟨false, 8621720559170733⟩, ⟨false, 8279586662919117⟩, ⟨false, 7962020786926332⟩, ⟨false, 7666809931998904⟩, ⟨false, 7391968726105754⟩, ⟨false, 7135714073270196⟩, ⟨false, 6896442773000206⟩, ⟨false, 6672711750239400⟩, ⟨false, 6463220580471635⟩, ⟨false, 6266796033634595⟩, ⟨false, 6082378394609653⟩, ⟨false, 5909009347882384⟩, ⟨false, 5745821240055459⟩, ⟨false, 5592961100490396⟩, ⟨false, 5448857767511373⟩, ⟨false, 5312834086133788⟩, ⟨false, 5184299269899444⟩, ⟨false, 5062715124125891⟩, ⟨false, 4947590759608992⟩, ⟨false, 4838477882212230⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨649, 5600⟩, [(⟨false, 8392829614296663⟩, ⟨false, 96162951489153778⟩), (⟨false, 8609174835921651⟩, ⟨false, 95063516561067961⟩), (⟨false, 8812428560434632⟩, ⟨false, 93990023695813427⟩), (⟨false, 9003231023631557⟩, ⟨false, 92941763073282595⟩), (⟨false, 9182192916066914⟩, ⟨false, 91918016021750883⟩), (⟨false, 9349905186848832⟩, ⟨false, 90917985525830710⟩), (⟨false, 9506919914271778⟩, ⟨false, 89940975625939981⟩), (⟨false, 9653764242386308⟩, ⟨false, 88986313944338812⟩), (⟨false, 9790943536260086⟩, ⟨false, 88053349730784954⟩), (⟨false, 9918939701821996⟩, ⟨false, 87141452358118770⟩), (⟨false, 10038212245765291⟩, ⟨false, 86250025918064536⟩), (⟨false, 10149204340949177⟩, ⟨false, 85378603141731365⟩), (⟨false, 10252337499113077⟩, ⟨false, 84526485179267733⟩), (⟨false, 10348003153111415⟩, ⟨false, 83693120078462030⟩), (⟨false, 10436580997315030⟩, ⟨false, 82877973726894189⟩), (⟨false, 10518432957736259⟩, ⟨false, 82080530217425057⟩), (⟨false, 10593903998069277⟩, ⟨false, 81300289013265945⟩), (⟨false, 10663322889727119⟩, ⟨false, 80536765244023009⟩), (⟨false, 10727002947468819⟩, ⟨false, 79789490187525676⟩), (⟨false, 10785242732139984⟩, ⟨false, 79058010084138027⟩)]⟩,
      some ⟨⟨649, 5600⟩, ⟨13, 50⟩, [(⟨false, 13920718516292483⟩, ⟨false, 18730418067589752⟩), (⟨false, 13251298462208226⟩, ⟨false, 17265715154960853⟩), (⟨false, 12608478832724191⟩, ⟨false, 15934560474062002⟩), (⟨false, 11993118120112445⟩, ⟨false, 14722696171123168⟩), (⟨false, 11405475001983634⟩, ⟨false, 13617615255747480⟩), (⟨false, 10845365126251011⟩, ⟨false, 12608321466060974⟩), (⟨false, 10312282692555071⟩, ⟨false, 11685124871406401⟩), (⟨false, 9805494332995825⟩, ⟨false, 10839467570807375⟩), (⟨false, 9324111233926744⟩, ⟨false, 10063774775064144⟩), (⟨false, 8867144199983485⟩, ⟨false, 9351327331867514⟩), (⟨false, 8433545376197429⟩, ⟨false, 8696152394273545⟩), (⟨false, 8022239561933414⟩, ⟨false, 8092929465923401⟩), (⟨false, 7629865731622804⟩, ⟨false, 7536909500167890⟩), (⟨false, 7258330626711182⟩, ⟨false, 7023845100125176⟩), (⟨false, 6906551417618548⟩, ⟨false, 6549930175324770⟩), (⟨false, 6573334690795343⟩, ⟨false, 6111747668415727⟩), (⟨false, 6257572211632568⟩, ⟨false, 5706224181065039⟩), (⟨false, 5958233474481154⟩, ⟨false, 5330590508767584⟩), (⟨false, 5674359082649695⟩, ⟨false, 4982347245722400⟩), (⟨false, 5405054838696651⟩, ⟨false, 4659234748077148⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3199, 4096⟩, [⟨false, 1074514414571105⟩, ⟨false, 859438854711676⟩, ⟨false, 689802699169362⟩, ⟨false, 555473790234841⟩, ⟨false, 448705437211196⟩, ⟨false, 363542550091735⟩, ⟨false, 295384434133123⟩, ⟨false, 240660395535974⟩, ⟨false, 196587317938733⟩, ⟨false, 160987304997761⟩, ⟨false, 132149683273043⟩, ⟨false, 108726002868292⟩, ⟨false, 89649745929426⟩, ⟨false, 74057893501331⟩, ⟨false, 61291769737679⟩, ⟨false, 50826795442925⟩, ⟨false, 42227576852608⟩, ⟨false, 35145315743053⟩, ⟨false, 29289792758289⟩, ⟨false, 24443253844357⟩]⟩,
      some ⟨⟨3199, 4096⟩, ⟨1023, 1024⟩, [⟨false, 8621720559170733⟩, ⟨false, 8279586662919117⟩, ⟨false, 7962020786926332⟩, ⟨false, 7666809931998904⟩, ⟨false, 7391968726105754⟩, ⟨false, 7135714073270196⟩, ⟨false, 6896442773000206⟩, ⟨false, 6672711750239400⟩, ⟨false, 6463220580471635⟩, ⟨false, 6266796033634595⟩, ⟨false, 6082378394609653⟩, ⟨false, 5909009347882384⟩, ⟨false, 5745821240055459⟩, ⟨false, 5592961100490396⟩, ⟨false, 5448857767511373⟩, ⟨false, 5312834086133788⟩, ⟨false, 5184299269899444⟩, ⟨false, 5062715124125891⟩, ⟨false, 4947590759608992⟩, ⟨false, 4838477882212230⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C1.hHi prawitzN20S21C1.c ⟨⟨false, 40014714420252361⟩, ⟨false, 40014714420252362⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C1.highPanels = []))))))
    prawitzN20S21C1_fin

theorem prawitzN20S21C1_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C1 = true :=
  checkHCellSpec_of_cons prawitzN20S21C1_20To39_ok

private theorem prawitzN20S21C2_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C2.zetaLo = some ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨8539, 89600⟩, [(⟨false, 5122549015639532⟩, ⟨false, 86535215786502144⟩), (⟨false, 5293579672218046⟩, ⟨false, 85820278799961095⟩), (⟨false, 5458277015132989⟩, ⟨false, 85116973586335066⟩), (⟨false, 5616853489517044⟩, ⟨false, 84425061626355095⟩), (⟨false, 5769493795205185⟩, ⟨false, 83744315105398081⟩), (⟨false, 5916386937000984⟩, ⟨false, 83074512829190611⟩), (⟨false, 6057716202981043⟩, ⟨false, 82415434865993844⟩), (⟨false, 6193659333429434⟩, ⟨false, 81766926493913809⟩), (⟨false, 6324393942332894⟩, ⟨false, 81128843906426285⟩), (⟨false, 6450093190581470⟩, ⟨false, 80500868890245093⟩), (⟨false, 6570910594178648⟩, ⟨false, 79882801644273314⟩), (⟨false, 6687003438403809⟩, ⟨false, 79274446755941185⟩), (⟨false, 6798524233312373⟩, ⟨false, 78675615258477532⟩), (⟨false, 6905620855128966⟩, ⟨false, 78086118181846776⟩), (⟨false, 7008436683512252⟩, ⟨false, 77505772630996831⟩), (⟨false, 7107110734810798⟩, ⟨false, 76934399744835906⟩), (⟨false, 7201777791426078⟩, ⟨false, 76371824563255985⟩), (⟨false, 7292568527395252⟩, ⟨false, 75817875936567322⟩), (⟨false, 7379609630303194⟩, ⟨false, 75272386437119986⟩), (⟨false, 7463023919630063⟩, ⟨false, 74735192273058181⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C2.lowPanels =
      [some ⟨⟨8539, 89600⟩, ⟨7, 25⟩, [(⟨false, 16723288513640200⟩, ⟨false, 30145077176572628⟩), (⟨false, 16053093253827002⟩, ⟨false, 28236373897831127⟩), (⟨false, 15411456969786735⟩, ⟨false, 26482829747267432⟩), (⟨false, 14798316320091331⟩, ⟨false, 24868360553880458⟩), (⟨false, 14213159276054925⟩, ⟨false, 23378910632972176⟩), (⟨false, 13655170543208219⟩, ⟨false, 22002158265753391⟩), (⟨false, 13122963128478941⟩, ⟨false, 20727268310293005⟩), (⟨false, 12612116735995218⟩, ⟨false, 19544683873358930⟩), (⟨false, 12126762594414762⟩, ⟨false, 18445950422970314⟩), (⟨false, 11665190268037663⟩, ⟨false, 17423566901747406⟩), (⟨false, 11225838213781605⟩, ⟨false, 16470859363031065⟩), (⟨false, 10807277782734931⟩, ⟨false, 15581873436798373⟩), (⟨false, 10408199350010328⟩, ⟨false, 14751282574097578⟩), (⟨false, 10027400214532192⟩, ⟨false, 13974309544057646⟩), (⟨false, 9662698783939271⟩, ⟨false, 13246659088284471⟩), (⟨false, 9313712621996073⟩, ⟨false, 12564459991245607⟩), (⟨false, 8980499156806991⟩, ⟨false, 11924215116311842⟩), (⟨false, 8662037826128262⟩, ⟨false, 11322758197003363⟩), (⟨false, 8357409065716076⟩, ⟨false, 10757216371034287⟩), (⟨false, 8065780255049733⟩, ⟨false, 10224977608555371⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C2.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 484255895544241⟩, ⟨false, 370585494076502⟩, ⟨false, 284419440776237⟩, ⟨false, 218884553745414⟩, ⟨false, 168886369320565⟩, ⟨false, 130630844369083⟩, ⟨false, 101280137067922⟩, ⟨false, 78703192576288⟩, ⟨false, 61293886608910⟩, ⟨false, 47837663003195⟩, ⟨false, 37413218013116⟩, ⟨false, 29319672405872⟩, ⟨false, 23022386894982⟩, ⟨false, 18112486725055⟩, ⟨false, 14276515921657⟩, ⟨false, 11273609399619⟩, ⟨false, 8917580203886⟩, ⟨false, 7063225980188⟩, ⟨false, 5604538059986⟩, ⟨false, 4454823514846⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C2.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8014914187384512⟩, ⟨false, 7636286381986673⟩, ⟨false, 7288713606956999⟩, ⟨false, 6968794225238251⟩, ⟨false, 6673568874329941⟩, ⟨false, 6400489950637514⟩, ⟨false, 6147321435301063⟩, ⟨false, 5912250782550914⟩, ⟨false, 5693410570892172⟩, ⟨false, 5489252688187832⟩, ⟨false, 5298420369633873⟩, ⟨false, 5119709646379436⟩, ⟨false, 4952049791113871⟩, ⟨false, 4794557161497083⟩, ⟨false, 4646398435331631⟩, ⟨false, 4506725551039003⟩, ⟨false, 4374853750162850⟩, ⟨false, 4250167453819579⟩, ⟨false, 4132112120830656⟩, ⟨false, 4020187170473007⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨8539, 89600⟩, [(⟨false, 5122549015639532⟩, ⟨false, 86535215786502144⟩), (⟨false, 5293579672218046⟩, ⟨false, 85820278799961095⟩), (⟨false, 5458277015132989⟩, ⟨false, 85116973586335066⟩), (⟨false, 5616853489517044⟩, ⟨false, 84425061626355095⟩), (⟨false, 5769493795205185⟩, ⟨false, 83744315105398081⟩), (⟨false, 5916386937000984⟩, ⟨false, 83074512829190611⟩), (⟨false, 6057716202981043⟩, ⟨false, 82415434865993844⟩), (⟨false, 6193659333429434⟩, ⟨false, 81766926493913809⟩), (⟨false, 6324393942332894⟩, ⟨false, 81128843906426285⟩), (⟨false, 6450093190581470⟩, ⟨false, 80500868890245093⟩), (⟨false, 6570910594178648⟩, ⟨false, 79882801644273314⟩), (⟨false, 6687003438403809⟩, ⟨false, 79274446755941185⟩), (⟨false, 6798524233312373⟩, ⟨false, 78675615258477532⟩), (⟨false, 6905620855128966⟩, ⟨false, 78086118181846776⟩), (⟨false, 7008436683512252⟩, ⟨false, 77505772630996831⟩), (⟨false, 7107110734810798⟩, ⟨false, 76934399744835906⟩), (⟨false, 7201777791426078⟩, ⟨false, 76371824563255985⟩), (⟨false, 7292568527395252⟩, ⟨false, 75817875936567322⟩), (⟨false, 7379609630303194⟩, ⟨false, 75272386437119986⟩), (⟨false, 7463023919630063⟩, ⟨false, 74735192273058181⟩)]⟩,
      some ⟨⟨8539, 89600⟩, ⟨7, 25⟩, [(⟨false, 16723288513640200⟩, ⟨false, 30145077176572628⟩), (⟨false, 16053093253827002⟩, ⟨false, 28236373897831127⟩), (⟨false, 15411456969786735⟩, ⟨false, 26482829747267432⟩), (⟨false, 14798316320091331⟩, ⟨false, 24868360553880458⟩), (⟨false, 14213159276054925⟩, ⟨false, 23378910632972176⟩), (⟨false, 13655170543208219⟩, ⟨false, 22002158265753391⟩), (⟨false, 13122963128478941⟩, ⟨false, 20727268310293005⟩), (⟨false, 12612116735995218⟩, ⟨false, 19544683873358930⟩), (⟨false, 12126762594414762⟩, ⟨false, 18445950422970314⟩), (⟨false, 11665190268037663⟩, ⟨false, 17423566901747406⟩), (⟨false, 11225838213781605⟩, ⟨false, 16470859363031065⟩), (⟨false, 10807277782734931⟩, ⟨false, 15581873436798373⟩), (⟨false, 10408199350010328⟩, ⟨false, 14751282574097578⟩), (⟨false, 10027400214532192⟩, ⟨false, 13974309544057646⟩), (⟨false, 9662698783939271⟩, ⟨false, 13246659088284471⟩), (⟨false, 9313712621996073⟩, ⟨false, 12564459991245607⟩), (⟨false, 8980499156806991⟩, ⟨false, 11924215116311842⟩), (⟨false, 8662037826128262⟩, ⟨false, 11322758197003363⟩), (⟨false, 8357409065716076⟩, ⟨false, 10757216371034287⟩), (⟨false, 8065780255049733⟩, ⟨false, 10224977608555371⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 484255895544241⟩, ⟨false, 370585494076502⟩, ⟨false, 284419440776237⟩, ⟨false, 218884553745414⟩, ⟨false, 168886369320565⟩, ⟨false, 130630844369083⟩, ⟨false, 101280137067922⟩, ⟨false, 78703192576288⟩, ⟨false, 61293886608910⟩, ⟨false, 47837663003195⟩, ⟨false, 37413218013116⟩, ⟨false, 29319672405872⟩, ⟨false, 23022386894982⟩, ⟨false, 18112486725055⟩, ⟨false, 14276515921657⟩, ⟨false, 11273609399619⟩, ⟨false, 8917580203886⟩, ⟨false, 7063225980188⟩, ⟨false, 5604538059986⟩, ⟨false, 4454823514846⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8014914187384512⟩, ⟨false, 7636286381986673⟩, ⟨false, 7288713606956999⟩, ⟨false, 6968794225238251⟩, ⟨false, 6673568874329941⟩, ⟨false, 6400489950637514⟩, ⟨false, 6147321435301063⟩, ⟨false, 5912250782550914⟩, ⟨false, 5693410570892172⟩, ⟨false, 5489252688187832⟩, ⟨false, 5298420369633873⟩, ⟨false, 5119709646379436⟩, ⟨false, 4952049791113871⟩, ⟨false, 4794557161497083⟩, ⟨false, 4646398435331631⟩, ⟨false, 4506725551039003⟩, ⟨false, 4374853750162850⟩, ⟨false, 4250167453819579⟩, ⟨false, 4132112120830656⟩, ⟨false, 4020187170473007⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C2_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C2.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C2.hHi prawitzN20S21C2.c ⟨⟨false, 37931696851088499⟩, ⟨false, 37931696851088500⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C2.highPanels = []))))))
    prawitzN20S21C2_fin

theorem prawitzN20S21C2_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C2 = true :=
  checkHCellSpec_of_cons prawitzN20S21C2_20To39_ok

private theorem prawitzN20S21C3_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C3.zetaLo = some ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨971, 12800⟩, [(⟨false, 2877634585411494⟩, ⟨false, 73793062972012333⟩), (⟨false, 2990357077061175⟩, ⟨false, 73378630703191386⟩), (⟨false, 3100531374733134⟩, ⟨false, 72968619164130320⟩), (⟨false, 3208219866842939⟩, ⟨false, 72562965757076820⟩), (⟨false, 3313462538129070⟩, ⟨false, 72161614233910646⟩), (⟨false, 3416308493218155⟩, ⟨false, 71764510721016065⟩), (⟨false, 3516805896241455⟩, ⟨false, 71371598467869500⟩), (⟨false, 3615001988418419⟩, ⟨false, 70982823383085122⟩), (⟨false, 3710943105316427⟩, ⟨false, 70598132143544943⟩), (⟨false, 3804674693792594⟩, ⟨false, 70217489335817181⟩), (⟨false, 3896241328623501⟩, ⟨false, 69840830495514357⟩), (⟨false, 3985686728828460⟩, ⟨false, 69468100901649621⟩), (⟨false, 4073054702394480⟩, ⟨false, 69099250148666666⟩), (⟨false, 4158386637086630⟩, ⟨false, 68734228581496719⟩), (⟨false, 4241723678378231⟩, ⟨false, 68373007119395207⟩), (⟨false, 4323106285539097⟩, ⟨false, 68015519673125433⟩), (⟨false, 4402574629480471⟩, ⟨false, 67661717247222429⟩), (⟨false, 4480167826493196⟩, ⟨false, 67311552867326131⟩), (⟨false, 4555923502620559⟩, ⟨false, 66964980232055118⟩), (⟨false, 4629879094245820⟩, ⟨false, 66621953789119993⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C3.lowPanels =
      [some ⟨⟨971, 12800⟩, ⟨9931, 44800⟩, [(⟨false, 16561177107448238⟩, ⟨false, 41899742691464387⟩), (⟨false, 16223648673175732⟩, ⟨false, 39861356414393720⟩), (⟨false, 15877656038329127⟩, ⟨false, 37955190250169119⟩), (⟨false, 15526737934142822⟩, ⟨false, 36170399119070184⟩), (⟨false, 15173783913062910⟩, ⟨false, 34497183048556238⟩), (⟨false, 14821138959144153⟩, ⟨false, 32926675390863042⟩), (⟨false, 14470691981856498⟩, ⟨false, 31450843844120979⟩), (⟨false, 14123950625135706⟩, ⟨false, 30062402740063379⟩), (⟨false, 13782104460702153⟩, ⟨false, 28754735252178702⟩), (⟨false, 13446078325620537⟩, ⟨false, 27521824344665817⟩), (⟨false, 13116577300851104⟩, ⟨false, 26358191427926626⟩), (⟨false, 12794124603385688⟩, ⟨false, 25258841813309459⟩), (⟨false, 12479093473701097⟩, ⟨false, 24219216170775528⟩), (⟨false, 12171733977777606⟩, ⟨false, 23235147290162587⟩), (⟨false, 11872195504626534⟩, ⟨false, 22302821531558520⟩), (⟨false, 11580545622570104⟩, ⟨false, 21418744424532000⟩), (⟨false, 11296785857369000⟩, ⟨false, 20579709940953481⟩), (⟨false, 11020864870097362⟩, ⟨false, 19782773023056785⟩), (⟨false, 10752689440204790⟩, ⟨false, 19025224998266057⟩), (⟨false, 10492133597589921⟩, ⟨false, 18304571556037772⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C3.lowPanels =
      [some ⟨⟨9931, 44800⟩, ⟨7, 25⟩, [(⟨false, 2052726938806171⟩, ⟨false, 981666260903401⟩), (⟨false, 1784281637042255⟩, ⟨false, 810882699712613⟩), (⟨false, 1548777929283758⟩, ⟨false, 670283890893822⟩), (⟨false, 1342758460145505⟩, ⟨false, 554450909689950⟩), (⟨false, 1162968331874927⟩, ⟨false, 458952707738443⟩), (⟨false, 1006393831843531⟩, ⟨false, 380163310211989⟩), (⟨false, 870280072187049⟩, ⟨false, 315113330970209⟩), (⟨false, 749226641863238⟩, ⟨false, 261369274001803⟩), (⟨false, 644158888281628⟩, ⟨false, 216935348800467⟩), (⟨false, 554012726993366⟩, ⟨false, 180173540928907⟩), (⟨false, 476645262011384⟩, ⟨false, 149738495372275⟩), (⟨false, 410224991554040⟩, ⟨false, 124524428190868⟩), (⟨false, 353185847700223⟩, ⟨false, 103621812556745⟩), (⟨false, 304188180248832⟩, ⟨false, 86282013434375⟩), (⟨false, 261974558025746⟩, ⟨false, 71888390940514⟩), (⟨false, 224130111125832⟩, ⟨false, 59932671843516⟩), (⟨false, 191939905882436⟩, ⟨false, 49995614626230⟩), (⟨false, 164530097022464⟩, ⟨false, 41731176396095⟩), (⟨false, 141166597511047⟩, ⟨false, 34853538008099⟩), (⟨false, 121231936369799⟩, ⟨false, 29126463770157⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C3.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 500869606680271⟩, ⟨false, 384179619448977⟩, ⟨false, 295551138074731⟩, ⟨false, 228006704919475⟩, ⟨false, 176367130708777⟩, ⟨false, 136769676066710⟩, ⟨false, 106320844467949⟩, ⟨false, 82844486896344⟩, ⟨false, 64697914468748⟩, ⟨false, 50636888781576⟩, ⟨false, 39715977799064⟩, ⟨false, 31214659993809⟩, ⟨false, 24582282277858⟩, ⟨false, 19396895989905⟩, ⟨false, 15334357592855⟩, ⟨false, 12145055032781⟩, ⟨false, 9636322134784⟩, ⟨false, 7659111527620⟩, ⟨false, 6097171378567⟩, ⟨false, 4861166011418⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C3.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8416054048052333⟩, ⟨false, 8028949217815634⟩, ⟨false, 7673004428935122⟩, ⟨false, 7345090739554067⟩, ⟨false, 7042157718211721⟩, ⟨false, 6761672117352672⟩, ⟨false, 6501404438443356⟩, ⟨false, 6259395575555491⟩, ⟨false, 6034065721361925⟩, ⟨false, 5823716216312883⟩, ⟨false, 5626980917531101⟩, ⟨false, 5442644884747048⟩, ⟨false, 5269625389842564⟩, ⟨false, 5106955523376026⟩, ⟨false, 4953814663201974⟩, ⟨false, 4809498148917593⟩, ⟨false, 4673197973787179⟩, ⟨false, 4544286209569417⟩, ⟨false, 4422196377858892⟩, ⟨false, 4306416440145996⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C3_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C3
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨971, 12800⟩, [(⟨false, 2877634585411494⟩, ⟨false, 73793062972012333⟩), (⟨false, 2990357077061175⟩, ⟨false, 73378630703191386⟩), (⟨false, 3100531374733134⟩, ⟨false, 72968619164130320⟩), (⟨false, 3208219866842939⟩, ⟨false, 72562965757076820⟩), (⟨false, 3313462538129070⟩, ⟨false, 72161614233910646⟩), (⟨false, 3416308493218155⟩, ⟨false, 71764510721016065⟩), (⟨false, 3516805896241455⟩, ⟨false, 71371598467869500⟩), (⟨false, 3615001988418419⟩, ⟨false, 70982823383085122⟩), (⟨false, 3710943105316427⟩, ⟨false, 70598132143544943⟩), (⟨false, 3804674693792594⟩, ⟨false, 70217489335817181⟩), (⟨false, 3896241328623501⟩, ⟨false, 69840830495514357⟩), (⟨false, 3985686728828460⟩, ⟨false, 69468100901649621⟩), (⟨false, 4073054702394480⟩, ⟨false, 69099250148666666⟩), (⟨false, 4158386637086630⟩, ⟨false, 68734228581496719⟩), (⟨false, 4241723678378231⟩, ⟨false, 68373007119395207⟩), (⟨false, 4323106285539097⟩, ⟨false, 68015519673125433⟩), (⟨false, 4402574629480471⟩, ⟨false, 67661717247222429⟩), (⟨false, 4480167826493196⟩, ⟨false, 67311552867326131⟩), (⟨false, 4555923502620559⟩, ⟨false, 66964980232055118⟩), (⟨false, 4629879094245820⟩, ⟨false, 66621953789119993⟩)]⟩,
      some ⟨⟨971, 12800⟩, ⟨9931, 44800⟩, [(⟨false, 16561177107448238⟩, ⟨false, 41899742691464387⟩), (⟨false, 16223648673175732⟩, ⟨false, 39861356414393720⟩), (⟨false, 15877656038329127⟩, ⟨false, 37955190250169119⟩), (⟨false, 15526737934142822⟩, ⟨false, 36170399119070184⟩), (⟨false, 15173783913062910⟩, ⟨false, 34497183048556238⟩), (⟨false, 14821138959144153⟩, ⟨false, 32926675390863042⟩), (⟨false, 14470691981856498⟩, ⟨false, 31450843844120979⟩), (⟨false, 14123950625135706⟩, ⟨false, 30062402740063379⟩), (⟨false, 13782104460702153⟩, ⟨false, 28754735252178702⟩), (⟨false, 13446078325620537⟩, ⟨false, 27521824344665817⟩), (⟨false, 13116577300851104⟩, ⟨false, 26358191427926626⟩), (⟨false, 12794124603385688⟩, ⟨false, 25258841813309459⟩), (⟨false, 12479093473701097⟩, ⟨false, 24219216170775528⟩), (⟨false, 12171733977777606⟩, ⟨false, 23235147290162587⟩), (⟨false, 11872195504626534⟩, ⟨false, 22302821531558520⟩), (⟨false, 11580545622570104⟩, ⟨false, 21418744424532000⟩), (⟨false, 11296785857369000⟩, ⟨false, 20579709940953481⟩), (⟨false, 11020864870097362⟩, ⟨false, 19782773023056785⟩), (⟨false, 10752689440204790⟩, ⟨false, 19025224998266057⟩), (⟨false, 10492133597589921⟩, ⟨false, 18304571556037772⟩)]⟩,
      some ⟨⟨9931, 44800⟩, ⟨7, 25⟩, [(⟨false, 2052726938806171⟩, ⟨false, 981666260903401⟩), (⟨false, 1784281637042255⟩, ⟨false, 810882699712613⟩), (⟨false, 1548777929283758⟩, ⟨false, 670283890893822⟩), (⟨false, 1342758460145505⟩, ⟨false, 554450909689950⟩), (⟨false, 1162968331874927⟩, ⟨false, 458952707738443⟩), (⟨false, 1006393831843531⟩, ⟨false, 380163310211989⟩), (⟨false, 870280072187049⟩, ⟨false, 315113330970209⟩), (⟨false, 749226641863238⟩, ⟨false, 261369274001803⟩), (⟨false, 644158888281628⟩, ⟨false, 216935348800467⟩), (⟨false, 554012726993366⟩, ⟨false, 180173540928907⟩), (⟨false, 476645262011384⟩, ⟨false, 149738495372275⟩), (⟨false, 410224991554040⟩, ⟨false, 124524428190868⟩), (⟨false, 353185847700223⟩, ⟨false, 103621812556745⟩), (⟨false, 304188180248832⟩, ⟨false, 86282013434375⟩), (⟨false, 261974558025746⟩, ⟨false, 71888390940514⟩), (⟨false, 224130111125832⟩, ⟨false, 59932671843516⟩), (⟨false, 191939905882436⟩, ⟨false, 49995614626230⟩), (⟨false, 164530097022464⟩, ⟨false, 41731176396095⟩), (⟨false, 141166597511047⟩, ⟨false, 34853538008099⟩), (⟨false, 121231936369799⟩, ⟨false, 29126463770157⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 500869606680271⟩, ⟨false, 384179619448977⟩, ⟨false, 295551138074731⟩, ⟨false, 228006704919475⟩, ⟨false, 176367130708777⟩, ⟨false, 136769676066710⟩, ⟨false, 106320844467949⟩, ⟨false, 82844486896344⟩, ⟨false, 64697914468748⟩, ⟨false, 50636888781576⟩, ⟨false, 39715977799064⟩, ⟨false, 31214659993809⟩, ⟨false, 24582282277858⟩, ⟨false, 19396895989905⟩, ⟨false, 15334357592855⟩, ⟨false, 12145055032781⟩, ⟨false, 9636322134784⟩, ⟨false, 7659111527620⟩, ⟨false, 6097171378567⟩, ⟨false, 4861166011418⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8416054048052333⟩, ⟨false, 8028949217815634⟩, ⟨false, 7673004428935122⟩, ⟨false, 7345090739554067⟩, ⟨false, 7042157718211721⟩, ⟨false, 6761672117352672⟩, ⟨false, 6501404438443356⟩, ⟨false, 6259395575555491⟩, ⟨false, 6034065721361925⟩, ⟨false, 5823716216312883⟩, ⟨false, 5626980917531101⟩, ⟨false, 5442644884747048⟩, ⟨false, 5269625389842564⟩, ⟨false, 5106955523376026⟩, ⟨false, 4953814663201974⟩, ⟨false, 4809498148917593⟩, ⟨false, 4673197973787179⟩, ⟨false, 4544286209569417⟩, ⟨false, 4422196377858892⟩, ⟨false, 4306416440145996⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C3_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C3 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C3_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C3.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C3_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C3.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C3_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C3.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C3_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S21C3.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C3.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C3_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C3.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C3_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C3.hHi prawitzN20S21C3.c ⟨⟨false, 36861955665820904⟩, ⟨false, 36861955665820905⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C3.highPanels = []))))))
    prawitzN20S21C3_fin

theorem prawitzN20S21C3_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C3 = true :=
  checkHCellSpec_of_cons prawitzN20S21C3_20To39_ok

private theorem prawitzN20S21C4_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C4.zetaLo = some ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨12723, 179200⟩, [(⟨false, 2402694671782059⟩, ⟨false, 70134882421670549⟩), (⟨false, 2499907638030321⟩, ⟨false, 69784418904852923⟩), (⟨false, 2595209478096845⟩, ⟨false, 69437244487840618⟩), (⟨false, 2688633732747972⟩, ⟨false, 69093321741212786⟩), (⟨false, 2780213376404947⟩, ⟨false, 68752613702790800⟩), (⟨false, 2869980826558837⟩, ⟨false, 68415099170562244⟩), (⟨false, 2957967953030005⟩, ⟨false, 68080732862309536⟩), (⟨false, 3044206087074758⟩, ⟨false, 67749474106051158⟩), (⟨false, 3128726558722889⟩, ⟨false, 67421287692360749⟩), (⟨false, 3211559671050532⟩, ⟨false, 67096156066566816⟩), (⟨false, 3292734806972346⟩, ⟨false, 66774032252674749⟩), (⟨false, 3372281238268974⟩, ⟨false, 66454878643984060⟩), (⟨false, 3450228664263993⟩, ⟨false, 66138661710271036⟩), (⟨false, 3526604710709189⟩, ⟨false, 65825348375685733⟩), (⟨false, 3601437086922471⟩, ⟨false, 65514925847761511⟩), (⟨false, 3674753137702593⟩, ⟨false, 65207344039681674⟩), (⟨false, 3746580231698071⟩, ⟨false, 64902569677537931⟩), (⟨false, 3816944993207562⟩, ⟨false, 64600571232571346⟩), (⟨false, 3885872862241876⟩, ⟨false, 64301317577868540⟩), (⟨false, 3953389380891542⟩, ⟨false, 64004778069213672⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C4.lowPanels =
      [some ⟨⟨12723, 179200⟩, ⟨453, 2240⟩, [(⟨false, 15549268744606847⟩, ⟨false, 44589324364098350⟩), (⟨false, 15346062592222175⟩, ⟨false, 42618182175539838⟩), (⟨false, 15125579396929410⟩, ⟨false, 40762512384549525⟩), (⟨false, 14891447847669536⟩, ⟨false, 39013875580199564⟩), (⟨false, 14646772324124534⟩, ⟨false, 37364559097530144⟩), (⟨false, 14394204640732677⟩, ⟨false, 35807496684486997⟩), (⟨false, 14136002724291545⟩, ⟨false, 34336208085839607⟩), (⟨false, 13874083644364627⟩, ⟨false, 32944745068424816⟩), (⟨false, 13610070065598576⟩, ⟨false, 31627643375548697⟩), (⟨false, 13345329861508573⟩, ⟨false, 30379878964248535⟩), (⟨false, 13081010871275902⟩, ⟨false, 29196828545646479⟩), (⟨false, 12818071133787651⟩, ⟨false, 28074233926252599⟩), (⟨false, 12557305174898660⟩, ⟨false, 27008169759701893⟩), (⟨false, 12299366851394891⟩, ⟨false, 25995014366219387⟩), (⟨false, 12044789191698170⟩, ⟨false, 25031423312780341⟩), (⟨false, 11794001617847418⟩, ⟨false, 24114305478794267⟩), (⟨false, 11547344884733474⟩, ⟨false, 23240801360607205⟩), (⟨false, 11305084030088355⟩, ⟨false, 22408263393555922⟩), (⟨false, 11067419591577656⟩, ⟨false, 21614238093049015⟩), (⟨false, 10834497314852922⟩, ⟨false, 20856449836485453⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C4.lowPanels =
      [some ⟨⟨453, 2240⟩, ⟨7, 25⟩, [(⟨false, 3326016898594940⟩, ⟨false, 1945885313558779⟩), (⟨false, 2942612478829246⟩, ⟨false, 1643833678002450⟩), (⟨false, 2600108202706373⟩, ⟨false, 1389869947087088⟩), (⟨false, 2294974108243520⟩, ⟨false, 1176129457167642⟩), (⟨false, 2023760268506079⟩, ⟨false, 996070051678535⟩), (⟨false, 1783169404674403⟩, ⟨false, 844243419654571⟩), (⟨false, 1570101574105318⟩, ⟨false, 716107048518796⟩), (⟨false, 1379544597305859⟩, ⟨false, 607869392920302⟩), (⟨false, 1210337772413757⟩, ⟨false, 516362240397321⟩), (⟨false, 1061924605034418⟩, ⟨false, 438935371291214⟩), (⟨false, 931739936834906⟩, ⟨false, 373369515448718⟩), (⟨false, 817537854314997⟩, ⟨false, 317804342637446⟩), (⟨false, 717351171416911⟩, ⟨false, 270678820077877⟩), (⟨false, 629456264198460⟩, ⟨false, 230681755467801⟩), (⟨false, 552342497962688⟩, ⟨false, 196710738605881⟩), (⟨false, 483339025521193⟩, ⟨false, 167838016347321⟩), (⟨false, 422841061149562⟩, ⟨false, 143282097971302⟩), (⟨false, 370056520241551⟩, ⟨false, 122384102268957⟩), (⟨false, 323973678305706⟩, ⟨false, 104588032792289⟩), (⟨false, 283719152994380⟩, ⟨false, 89424311035038⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C4.highPanels =
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 509452877011150⟩, ⟨false, 391213022565000⟩, ⟨false, 301317712657388⟩, ⟨false, 232737232582954⟩, ⟨false, 180249799054174⟩, ⟨false, 139958016343420⟩, ⟨false, 108940206481117⟩, ⟨false, 84997299286121⟩, ⟨false, 66467949666699⟩, ⟨false, 52092719026297⟩, ⟨false, 40913776787100⟩, ⟨false, 32200476395568⟩, ⟨false, 25393887220400⟩, ⟨false, 20065286643599⟩, ⟨false, 15884982769980⟩, ⟨false, 12598815658316⟩, ⟨false, 10010389024961⟩, ⟨false, 7967594607098⟩, ⟨false, 6352363261859⟩, ⟨false, 5072840322412⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C4.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8629631323852473⟩, ⟨false, 8238625225095170⟩, ⟨false, 7878822190419827⟩, ⟨false, 7547087378281575⟩, ⟨false, 7240476389394226⟩, ⟨false, 6956416997404916⟩, ⟨false, 6692686527519470⟩, ⟨false, 6447322508307360⟩, ⟨false, 6218690127454292⟩, ⟨false, 6005223027701054⟩, ⟨false, 5805484719386276⟩, ⟨false, 5618257684935875⟩, ⟨false, 5442455953057522⟩, ⟨false, 5277108922118724⟩, ⟨false, 5121347354273106⟩, ⟨false, 4974497866431316⟩, ⟨false, 4835808752274442⟩, ⟨false, 4704596939712125⟩, ⟨false, 4580291859218759⟩, ⟨false, 4462377486293276⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C4_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C4
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨12723, 179200⟩, [(⟨false, 2402694671782059⟩, ⟨false, 70134882421670549⟩), (⟨false, 2499907638030321⟩, ⟨false, 69784418904852923⟩), (⟨false, 2595209478096845⟩, ⟨false, 69437244487840618⟩), (⟨false, 2688633732747972⟩, ⟨false, 69093321741212786⟩), (⟨false, 2780213376404947⟩, ⟨false, 68752613702790800⟩), (⟨false, 2869980826558837⟩, ⟨false, 68415099170562244⟩), (⟨false, 2957967953030005⟩, ⟨false, 68080732862309536⟩), (⟨false, 3044206087074758⟩, ⟨false, 67749474106051158⟩), (⟨false, 3128726558722889⟩, ⟨false, 67421287692360749⟩), (⟨false, 3211559671050532⟩, ⟨false, 67096156066566816⟩), (⟨false, 3292734806972346⟩, ⟨false, 66774032252674749⟩), (⟨false, 3372281238268974⟩, ⟨false, 66454878643984060⟩), (⟨false, 3450228664263993⟩, ⟨false, 66138661710271036⟩), (⟨false, 3526604710709189⟩, ⟨false, 65825348375685733⟩), (⟨false, 3601437086922471⟩, ⟨false, 65514925847761511⟩), (⟨false, 3674753137702593⟩, ⟨false, 65207344039681674⟩), (⟨false, 3746580231698071⟩, ⟨false, 64902569677537931⟩), (⟨false, 3816944993207562⟩, ⟨false, 64600571232571346⟩), (⟨false, 3885872862241876⟩, ⟨false, 64301317577868540⟩), (⟨false, 3953389380891542⟩, ⟨false, 64004778069213672⟩)]⟩,
      some ⟨⟨12723, 179200⟩, ⟨453, 2240⟩, [(⟨false, 15549268744606847⟩, ⟨false, 44589324364098350⟩), (⟨false, 15346062592222175⟩, ⟨false, 42618182175539838⟩), (⟨false, 15125579396929410⟩, ⟨false, 40762512384549525⟩), (⟨false, 14891447847669536⟩, ⟨false, 39013875580199564⟩), (⟨false, 14646772324124534⟩, ⟨false, 37364559097530144⟩), (⟨false, 14394204640732677⟩, ⟨false, 35807496684486997⟩), (⟨false, 14136002724291545⟩, ⟨false, 34336208085839607⟩), (⟨false, 13874083644364627⟩, ⟨false, 32944745068424816⟩), (⟨false, 13610070065598576⟩, ⟨false, 31627643375548697⟩), (⟨false, 13345329861508573⟩, ⟨false, 30379878964248535⟩), (⟨false, 13081010871275902⟩, ⟨false, 29196828545646479⟩), (⟨false, 12818071133787651⟩, ⟨false, 28074233926252599⟩), (⟨false, 12557305174898660⟩, ⟨false, 27008169759701893⟩), (⟨false, 12299366851394891⟩, ⟨false, 25995014366219387⟩), (⟨false, 12044789191698170⟩, ⟨false, 25031423312780341⟩), (⟨false, 11794001617847418⟩, ⟨false, 24114305478794267⟩), (⟨false, 11547344884733474⟩, ⟨false, 23240801360607205⟩), (⟨false, 11305084030088355⟩, ⟨false, 22408263393555922⟩), (⟨false, 11067419591577656⟩, ⟨false, 21614238093049015⟩), (⟨false, 10834497314852922⟩, ⟨false, 20856449836485453⟩)]⟩,
      some ⟨⟨453, 2240⟩, ⟨7, 25⟩, [(⟨false, 3326016898594940⟩, ⟨false, 1945885313558779⟩), (⟨false, 2942612478829246⟩, ⟨false, 1643833678002450⟩), (⟨false, 2600108202706373⟩, ⟨false, 1389869947087088⟩), (⟨false, 2294974108243520⟩, ⟨false, 1176129457167642⟩), (⟨false, 2023760268506079⟩, ⟨false, 996070051678535⟩), (⟨false, 1783169404674403⟩, ⟨false, 844243419654571⟩), (⟨false, 1570101574105318⟩, ⟨false, 716107048518796⟩), (⟨false, 1379544597305859⟩, ⟨false, 607869392920302⟩), (⟨false, 1210337772413757⟩, ⟨false, 516362240397321⟩), (⟨false, 1061924605034418⟩, ⟨false, 438935371291214⟩), (⟨false, 931739936834906⟩, ⟨false, 373369515448718⟩), (⟨false, 817537854314997⟩, ⟨false, 317804342637446⟩), (⟨false, 717351171416911⟩, ⟨false, 270678820077877⟩), (⟨false, 629456264198460⟩, ⟨false, 230681755467801⟩), (⟨false, 552342497962688⟩, ⟨false, 196710738605881⟩), (⟨false, 483339025521193⟩, ⟨false, 167838016347321⟩), (⟨false, 422841061149562⟩, ⟨false, 143282097971302⟩), (⟨false, 370056520241551⟩, ⟨false, 122384102268957⟩), (⟨false, 323973678305706⟩, ⟨false, 104588032792289⟩), (⟨false, 283719152994380⟩, ⟨false, 89424311035038⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨3, 4⟩, [⟨false, 509452877011150⟩, ⟨false, 391213022565000⟩, ⟨false, 301317712657388⟩, ⟨false, 232737232582954⟩, ⟨false, 180249799054174⟩, ⟨false, 139958016343420⟩, ⟨false, 108940206481117⟩, ⟨false, 84997299286121⟩, ⟨false, 66467949666699⟩, ⟨false, 52092719026297⟩, ⟨false, 40913776787100⟩, ⟨false, 32200476395568⟩, ⟨false, 25393887220400⟩, ⟨false, 20065286643599⟩, ⟨false, 15884982769980⟩, ⟨false, 12598815658316⟩, ⟨false, 10010389024961⟩, ⟨false, 7967594607098⟩, ⟨false, 6352363261859⟩, ⟨false, 5072840322412⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 8629631323852473⟩, ⟨false, 8238625225095170⟩, ⟨false, 7878822190419827⟩, ⟨false, 7547087378281575⟩, ⟨false, 7240476389394226⟩, ⟨false, 6956416997404916⟩, ⟨false, 6692686527519470⟩, ⟨false, 6447322508307360⟩, ⟨false, 6218690127454292⟩, ⟨false, 6005223027701054⟩, ⟨false, 5805484719386276⟩, ⟨false, 5618257684935875⟩, ⟨false, 5442455953057522⟩, ⟨false, 5277108922118724⟩, ⟨false, 5121347354273106⟩, ⟨false, 4974497866431316⟩, ⟨false, 4835808752274442⟩, ⟨false, 4704596939712125⟩, ⟨false, 4580291859218759⟩, ⟨false, 4462377486293276⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C4_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C4 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C4_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C4_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C4_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C4_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S21C4.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C4.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C4_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C4.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C4_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C4.hHi prawitzN20S21C4.c ⟨⟨false, 36320026973015691⟩, ⟨false, 36320026973015692⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C4.highPanels = []))))))
    prawitzN20S21C4_fin

theorem prawitzN20S21C4_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C4 = true :=
  checkHCellSpec_of_cons prawitzN20S21C4_20To39_ok

private theorem prawitzN20S21C5_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C5.zetaLo = some ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C5.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨12723, 179200⟩, [(⟨false, 2394856344924154⟩, ⟨false, 70134882421670549⟩), (⟨false, 2491753816174659⟩, ⟨false, 69784418904852923⟩), (⟨false, 2586746530546409⟩, ⟨false, 69437244487840618⟩), (⟨false, 2679867916703445⟩, ⟨false, 69093321741212786⟩), (⟨false, 2771150838860856⟩, ⟨false, 68752613702790800⟩), (⟨false, 2860627606168134⟩, ⟨false, 68415099170562244⟩), (⟨false, 2948329981937599⟩, ⟨false, 68080732862309536⟩), (⟨false, 3034289192720544⟩, ⟨false, 67749474106051158⟩), (⟨false, 3118536463949834⟩, ⟨false, 67421287692360749⟩), (⟨false, 3201101997503939⟩, ⟨false, 67096156066566816⟩), (⟨false, 3282015077977008⟩, ⟨false, 66774032252674749⟩), (⟨false, 3361304879339608⟩, ⟨false, 66454878643984060⟩), (⟨false, 3439001001880740⟩, ⟨false, 66138661710271036⟩), (⟨false, 3515130978931272⟩, ⟨false, 65825348375685733⟩), (⟨false, 3589722427172628⟩, ⟨false, 65514925847761511⟩), (⟨false, 3662802600044010⟩, ⟨false, 65207344039681674⟩), (⟨false, 3734398774850981⟩, ⟨false, 64902569677537931⟩), (⟨false, 3804537487041442⟩, ⟨false, 64600571232571346⟩), (⟨false, 3873244091475623⟩, ⟨false, 64301317577868540⟩), (⟨false, 3940544044918353⟩, ⟨false, 64004778069213672⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C5.lowPanels =
      [some ⟨⟨12723, 179200⟩, ⟨8189, 44800⟩, [(⟨false, 13727534469610236⟩, ⟨false, 42941088945019867⟩), (⟨false, 13640905130442181⟩, ⟨false, 41156647061552183⟩), (⟨false, 13532605733622678⟩, ⟨false, 39466408851466073⟩), (⟨false, 13405797499445910⟩, ⟨false, 37864363794792009⟩), (⟨false, 13263277322715019⟩, ⟨false, 36344949894704586⟩), (⟨false, 13107519387040343⟩, ⟨false, 34903005310943940⟩), (⟨false, 12940708496048824⟩, ⟨false, 33533736226843503⟩), (⟨false, 12764771825616932⟩, ⟨false, 32232687899887445⟩), (⟨false, 12581407573967743⟩, ⟨false, 30995718759910323⟩), (⟨false, 12392109736877763⟩, ⟨false, 29818976241346272⟩), (⟨false, 12198190543049798⟩, ⟨false, 28698874663949224⟩), (⟨false, 12000800504422781⟩, ⟨false, 27632074919986041⟩), (⟨false, 11800946330977621⟩, ⟨false, 26615465807435435⟩), (⟨false, 11599506933721081⟩, ⟨false, 25646146869929857⟩), (⟨false, 11397247716320284⟩, ⟨false, 24721412616329904⟩), (⟨false, 11194833335045041⟩, ⟨false, 23838738003888139⟩), (⟨false, 10992839088007569⟩, ⟨false, 22995765079040077⟩), (⟨false, 10791761077948793⟩, ⟨false, 22190290679044139⟩), (⟨false, 10592025277809349⟩, ⟨false, 21420255106060603⟩), (⟨false, 10393995614863495⟩, ⟨false, 20683731692886086⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C5.lowPanels =
      [some ⟨⟨8189, 44800⟩, ⟨7, 25⟩, [(⟨false, 5057950126902820⟩, ⟨false, 3592675374669214⟩), (⟨false, 4559121420751987⟩, ⟨false, 3103801347260332⟩), (⟨false, 4105523725885631⟩, ⟨false, 2684281391188424⟩), (⟨false, 3694093373919854⟩, ⟨false, 2323822222089188⟩), (⟨false, 3321688380119913⟩, ⟨false, 2013731278446438⟩), (⟨false, 2985190669856113⟩, ⟨false, 1746656093436293⟩), (⟨false, 2681575739973835⟩, ⟨false, 1516367964446242⟩), (⟨false, 2406214997236761⟩, ⟨false, 1317582096471015⟩), (⟨false, 2157027186462944⟩, ⟨false, 1145807823878642⟩), (⟨false, 1933801003315893⟩, ⟨false, 997223675264618⟩), (⟨false, 1733808275260460⟩, ⟨false, 868572989739587⟩), (⟨false, 1554612196415009⟩, ⟨false, 757076561429449⟩), (⟨false, 1394035097792830⟩, ⟨false, 660359415540971⟩), (⟨false, 1250130059535925⟩, ⟨false, 576389330924128⟩), (⟨false, 1121155840356103⟩, ⟨false, 503425142313696⟩), (⟨false, 1004420459071116⟩, ⟨false, 439973197853382⟩), (⟨false, 899630198379914⟩, ⟨false, 384750628237403⟩), (⟨false, 806011883305404⟩, ⟨false, 336654314288862⟩), (⟨false, 722329248318135⟩, ⟨false, 294734629298976⟩), (⟨false, 647491636502374⟩, ⟨false, 258173188491033⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C5.highPanels =
      [some ⟨⟨7, 25⟩, ⟨739, 1024⟩, [⟨false, 395259376678930⟩, ⟨false, 299701112284322⟩, ⟨false, 227985093900365⟩, ⟨false, 173969270817679⟩, ⟨false, 133146940345668⟩, ⟨false, 102196027108389⟩, ⟨false, 78657178493357⟩, ⟨false, 60702442963800⟩, ⟨false, 46968090293303⟩, ⟨false, 36433147878773⟩, ⟨false, 28330719116237⟩, ⟨false, 22082942283720⟩, ⟨false, 17253087070059⟩, ⟨false, 13510135022307⟩, ⟨false, 10602494822108⟩, ⟨false, 8338429655514⟩, ⟨false, 6571435621901⟩, ⟨false, 5189285383421⟩, ⟨false, 4105794371322⟩, ⟨false, 3254615764590⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C5.highPanels =
      [some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8842721609570205⟩, ⟨false, 8429166895040591⟩, ⟨false, 8050914551516132⟩, ⟨false, 7703998084460347⟩, ⟨false, 7384895344254577⟩, ⟨false, 7090489803966934⟩, ⟨false, 6818147192248415⟩, ⟨false, 6565574778404333⟩, ⟨false, 6330833037309618⟩, ⟨false, 6112220582232802⟩, ⟨false, 5908091052006726⟩, ⟨false, 5717088856447549⟩, ⟨false, 5538016710075461⟩, ⟨false, 5369814157566736⟩, ⟨false, 5211539330653018⟩, ⟨false, 5062410168464586⟩, ⟨false, 4921725584893776⟩, ⟨false, 4788715485411015⟩, ⟨false, 4662777775778930⟩, ⟨false, 4543370712565571⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C5_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C5
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨12723, 179200⟩, [(⟨false, 2394856344924154⟩, ⟨false, 70134882421670549⟩), (⟨false, 2491753816174659⟩, ⟨false, 69784418904852923⟩), (⟨false, 2586746530546409⟩, ⟨false, 69437244487840618⟩), (⟨false, 2679867916703445⟩, ⟨false, 69093321741212786⟩), (⟨false, 2771150838860856⟩, ⟨false, 68752613702790800⟩), (⟨false, 2860627606168134⟩, ⟨false, 68415099170562244⟩), (⟨false, 2948329981937599⟩, ⟨false, 68080732862309536⟩), (⟨false, 3034289192720544⟩, ⟨false, 67749474106051158⟩), (⟨false, 3118536463949834⟩, ⟨false, 67421287692360749⟩), (⟨false, 3201101997503939⟩, ⟨false, 67096156066566816⟩), (⟨false, 3282015077977008⟩, ⟨false, 66774032252674749⟩), (⟨false, 3361304879339608⟩, ⟨false, 66454878643984060⟩), (⟨false, 3439001001880740⟩, ⟨false, 66138661710271036⟩), (⟨false, 3515130978931272⟩, ⟨false, 65825348375685733⟩), (⟨false, 3589722427172628⟩, ⟨false, 65514925847761511⟩), (⟨false, 3662802600044010⟩, ⟨false, 65207344039681674⟩), (⟨false, 3734398774850981⟩, ⟨false, 64902569677537931⟩), (⟨false, 3804537487041442⟩, ⟨false, 64600571232571346⟩), (⟨false, 3873244091475623⟩, ⟨false, 64301317577868540⟩), (⟨false, 3940544044918353⟩, ⟨false, 64004778069213672⟩)]⟩,
      some ⟨⟨12723, 179200⟩, ⟨8189, 44800⟩, [(⟨false, 13727534469610236⟩, ⟨false, 42941088945019867⟩), (⟨false, 13640905130442181⟩, ⟨false, 41156647061552183⟩), (⟨false, 13532605733622678⟩, ⟨false, 39466408851466073⟩), (⟨false, 13405797499445910⟩, ⟨false, 37864363794792009⟩), (⟨false, 13263277322715019⟩, ⟨false, 36344949894704586⟩), (⟨false, 13107519387040343⟩, ⟨false, 34903005310943940⟩), (⟨false, 12940708496048824⟩, ⟨false, 33533736226843503⟩), (⟨false, 12764771825616932⟩, ⟨false, 32232687899887445⟩), (⟨false, 12581407573967743⟩, ⟨false, 30995718759910323⟩), (⟨false, 12392109736877763⟩, ⟨false, 29818976241346272⟩), (⟨false, 12198190543049798⟩, ⟨false, 28698874663949224⟩), (⟨false, 12000800504422781⟩, ⟨false, 27632074919986041⟩), (⟨false, 11800946330977621⟩, ⟨false, 26615465807435435⟩), (⟨false, 11599506933721081⟩, ⟨false, 25646146869929857⟩), (⟨false, 11397247716320284⟩, ⟨false, 24721412616329904⟩), (⟨false, 11194833335045041⟩, ⟨false, 23838738003888139⟩), (⟨false, 10992839088007569⟩, ⟨false, 22995765079040077⟩), (⟨false, 10791761077948793⟩, ⟨false, 22190290679044139⟩), (⟨false, 10592025277809349⟩, ⟨false, 21420255106060603⟩), (⟨false, 10393995614863495⟩, ⟨false, 20683731692886086⟩)]⟩,
      some ⟨⟨8189, 44800⟩, ⟨7, 25⟩, [(⟨false, 5057950126902820⟩, ⟨false, 3592675374669214⟩), (⟨false, 4559121420751987⟩, ⟨false, 3103801347260332⟩), (⟨false, 4105523725885631⟩, ⟨false, 2684281391188424⟩), (⟨false, 3694093373919854⟩, ⟨false, 2323822222089188⟩), (⟨false, 3321688380119913⟩, ⟨false, 2013731278446438⟩), (⟨false, 2985190669856113⟩, ⟨false, 1746656093436293⟩), (⟨false, 2681575739973835⟩, ⟨false, 1516367964446242⟩), (⟨false, 2406214997236761⟩, ⟨false, 1317582096471015⟩), (⟨false, 2157027186462944⟩, ⟨false, 1145807823878642⟩), (⟨false, 1933801003315893⟩, ⟨false, 997223675264618⟩), (⟨false, 1733808275260460⟩, ⟨false, 868572989739587⟩), (⟨false, 1554612196415009⟩, ⟨false, 757076561429449⟩), (⟨false, 1394035097792830⟩, ⟨false, 660359415540971⟩), (⟨false, 1250130059535925⟩, ⟨false, 576389330924128⟩), (⟨false, 1121155840356103⟩, ⟨false, 503425142313696⟩), (⟨false, 1004420459071116⟩, ⟨false, 439973197853382⟩), (⟨false, 899630198379914⟩, ⟨false, 384750628237403⟩), (⟨false, 806011883305404⟩, ⟨false, 336654314288862⟩), (⟨false, 722329248318135⟩, ⟨false, 294734629298976⟩), (⟨false, 647491636502374⟩, ⟨false, 258173188491033⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨739, 1024⟩, [⟨false, 395259376678930⟩, ⟨false, 299701112284322⟩, ⟨false, 227985093900365⟩, ⟨false, 173969270817679⟩, ⟨false, 133146940345668⟩, ⟨false, 102196027108389⟩, ⟨false, 78657178493357⟩, ⟨false, 60702442963800⟩, ⟨false, 46968090293303⟩, ⟨false, 36433147878773⟩, ⟨false, 28330719116237⟩, ⟨false, 22082942283720⟩, ⟨false, 17253087070059⟩, ⟨false, 13510135022307⟩, ⟨false, 10602494822108⟩, ⟨false, 8338429655514⟩, ⟨false, 6571435621901⟩, ⟨false, 5189285383421⟩, ⟨false, 4105794371322⟩, ⟨false, 3254615764590⟩]⟩,
      some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8842721609570205⟩, ⟨false, 8429166895040591⟩, ⟨false, 8050914551516132⟩, ⟨false, 7703998084460347⟩, ⟨false, 7384895344254577⟩, ⟨false, 7090489803966934⟩, ⟨false, 6818147192248415⟩, ⟨false, 6565574778404333⟩, ⟨false, 6330833037309618⟩, ⟨false, 6112220582232802⟩, ⟨false, 5908091052006726⟩, ⟨false, 5717088856447549⟩, ⟨false, 5538016710075461⟩, ⟨false, 5369814157566736⟩, ⟨false, 5211539330653018⟩, ⟨false, 5062410168464586⟩, ⟨false, 4921725584893776⟩, ⟨false, 4788715485411015⟩, ⟨false, 4662777775778930⟩, ⟨false, 4543370712565571⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C5_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C5 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C5_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C5.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C5_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C5.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C5_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C5.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C5_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S21C5.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C5.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C5_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C5.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C5_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C5.hHi prawitzN20S21C5.c ⟨⟨false, 36047298101570231⟩, ⟨false, 36047298101570232⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C5.highPanels = []))))))
    prawitzN20S21C5_fin

theorem prawitzN20S21C5_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C5 = true :=
  checkHCellSpec_of_cons prawitzN20S21C5_20To39_ok

private theorem prawitzN20S21C6_jsq :
    cellJsquareDI ⟨291, 200⟩ prawitzN20S21C6.zetaLo = some ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C6.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2963, 44800⟩, [(⟨false, 1985380680164095⟩, ⟨false, 66288926467229361⟩), (⟨false, 2068146514516105⟩, ⟨false, 65997228191584513⟩), (⟨false, 2149511113111808⟩, ⟨false, 65707920263114520⟩), (⟨false, 2229495795046861⟩, ⟨false, 65420978993598014⟩), (⟨false, 2308121566838509⟩, ⟨false, 65136380951975273⟩), (⟨false, 2385409126941536⟩, ⟨false, 64854102961404393⟩), (⟨false, 2461378870199329⟩, ⟨false, 64574122096352372⟩), (⟨false, 2536050892231034⟩, ⟨false, 64296415679720608⟩), (⟨false, 2609444993755713⟩, ⟨false, 64020961280004475⟩), (⟨false, 2681580684854422⟩, ⟨false, 63747753861421737⟩), (⟨false, 2752477189171048⟩, ⟨false, 63476758831835480⟩), (⟨false, 2822153448052859⟩, ⟨false, 63207950845532467⟩), (⟨false, 2890629043298529⟩, ⟨false, 62941308383534658⟩), (⟨false, 2957921703645779⟩, ⟨false, 62676810196799730⟩), (⟨false, 3024049447548349⟩, ⟨false, 62414455138065498⟩), (⟨false, 3089030133310310⟩, ⟨false, 62154204586907831⟩), (⟨false, 3152881841612998⟩, ⟨false, 61896036559747446⟩), (⟨false, 3215622107160311⟩, ⟨false, 61639930644796940⟩), (⟨false, 3277267476753654⟩, ⟨false, 61385866661421431⟩), (⟨false, 3337834786103098⟩, ⟨false, 61133824743614005⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C6.lowPanels =
      [some ⟨⟨2963, 44800⟩, ⟨3659, 22400⟩, [(⟨false, 11905157987919249⟩, ⟨false, 44116985710125507⟩), (⟨false, 11932085996824482⟩, ⟨false, 42521265914033743⟩), (⟨false, 11936744912167815⟩, ⟨false, 40997592605542004⟩), (⟨false, 11921494435376491⟩, ⟨false, 39542098019315306⟩), (⟨false, 11888480190667322⟩, ⟨false, 38151160639770771⟩), (⟨false, 11839654447719993⟩, ⟨false, 36821391211556379⟩), (⟨false, 11776791153173402⟩, ⟨false, 35549578046035561⟩), (⟨false, 11701501664279635⟩, ⟨false, 34332702408966874⟩), (⟨false, 11615249923556822⟩, ⟨false, 33167927639428281⟩), (⟨false, 11519363984707545⟩, ⟨false, 32052582851600900⟩), (⟨false, 11415047895026635⟩, ⟨false, 30984152307662676⟩), (⟨false, 11303393275632363⟩, ⟨false, 29960265612463601⟩), (⟨false, 11185388796148334⟩, ⟨false, 28978688700559241⟩), (⟨false, 11061929199833037⟩, ⟨false, 28037315239117914⟩), (⟨false, 10933823558920901⟩, ⟨false, 27134158659293036⟩), (⟨false, 10801802824967570⟩, ⟨false, 26267344714575193⟩), (⟨false, 10666526733579114⟩, ⟨false, 25435104529836692⟩), (⟨false, 10528590117941712⟩, ⟨false, 24635768107354222⟩), (⟨false, 10388528681018364⟩, ⟨false, 23867758258481401⟩), (⟨false, 10246824272107634⟩, ⟨false, 23129584931856571⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C6.lowPanels =
      [some ⟨⟨3659, 22400⟩, ⟨7, 25⟩, [(⟨false, 7195606431641478⟩, ⟨false, 6259538796729029⟩), (⟨false, 6600132691078461⟩, ⟨false, 5523242492964931⟩), (⟨false, 6049850613155411⟩, ⟨false, 4879362738172268⟩), (⟨false, 5542510092738831⟩, ⟨false, 4315446866391121⟩), (⟨false, 5075633864684187⟩, ⟨false, 3820845920132475⟩), (⟨false, 4646640068340194⟩, ⟨false, 3386434895070065⟩), (⟨false, 4252929831477988⟩, ⟨false, 3004379082967668⟩), (⟨false, 3890401897056413⟩, ⟨false, 2667938520758454⟩), (⟨false, 3556798462984042⟩, ⟨false, 2371303997474039⟩), (⟨false, 3252324515636377⟩, ⟨false, 2109459245030312⟩), (⟨false, 2974373592104372⟩, ⟨false, 1878064895317902⟩), (⟨false, 2720581636195395⟩, ⟨false, 1673360566136422⟩), (⟨false, 2488802768911793⟩, ⟨false, 1492082075691870⟩), (⟨false, 2276200021291191⟩, ⟨false, 1331391306601567⟩), (⟨false, 2082196861596030⟩, ⟨false, 1188816667374097⟩), (⟨false, 1905123977956613⟩, ⟨false, 1062202449725468⟩), (⟨false, 1743443138947717⟩, ⟨false, 949665668068133⟩), (⟨false, 1595554174978402⟩, ⟨false, 849559204572611⟩), (⟨false, 1460133824622504⟩, ⟨false, 760440278677852⟩), (⟨false, 1336507595082731⟩, ⟨false, 681043421385154⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C6.highPanels =
      [some ⟨⟨7, 25⟩, ⟨739, 1024⟩, [⟨false, 393670187314480⟩, ⟨false, 298261849979228⟩, ⟨false, 226711801377339⟩, ⟨false, 172863381835850⟩, ⟨false, 132200758215045⟩, ⟨false, 101396607883000⟩, ⟨false, 77989010647648⟩, ⟨false, 60149236625352⟩, ⟨false, 46513920357525⟩, ⟨false, 36063137909650⟩, ⟨false, 28031406465592⟩, ⟨false, 21842428152254⟩, ⟨false, 17061046805528⟩, ⟨false, 13357742311053⟩, ⟨false, 10482297217210⟩, ⟨false, 8244200921183⟩, ⟨false, 6498021682477⟩, ⟨false, 5132454455723⟩, ⟨false, 4062097505512⟩, ⟨false, 3221261033999⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C6.highPanels =
      [some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8941545421479333⟩, ⟨false, 8525725886592907⟩, ⟨false, 8145344172083320⟩, ⟨false, 7796400436328003⟩, ⟨false, 7475432134774064⟩, ⟨false, 7179285798206215⟩, ⟨false, 6905320332419114⟩, ⟨false, 6651235525592357⟩, ⟨false, 6415044167116120⟩, ⟨false, 6195115842197062⟩, ⟨false, 5989757786509009⟩, ⟨false, 5797606995244725⟩, ⟨false, 5617459125832486⟩, ⟨false, 5448247079057528⟩, ⟨false, 5289022787353921⟩, ⟨false, 5138948202978046⟩, ⟨false, 4997415889336483⟩, ⟨false, 4863602353467688⟩, ⟨false, 4736901103984707⟩, ⟨false, 4616766410890514⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S21C6_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C6
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2963, 44800⟩, [(⟨false, 1985380680164095⟩, ⟨false, 66288926467229361⟩), (⟨false, 2068146514516105⟩, ⟨false, 65997228191584513⟩), (⟨false, 2149511113111808⟩, ⟨false, 65707920263114520⟩), (⟨false, 2229495795046861⟩, ⟨false, 65420978993598014⟩), (⟨false, 2308121566838509⟩, ⟨false, 65136380951975273⟩), (⟨false, 2385409126941536⟩, ⟨false, 64854102961404393⟩), (⟨false, 2461378870199329⟩, ⟨false, 64574122096352372⟩), (⟨false, 2536050892231034⟩, ⟨false, 64296415679720608⟩), (⟨false, 2609444993755713⟩, ⟨false, 64020961280004475⟩), (⟨false, 2681580684854422⟩, ⟨false, 63747753861421737⟩), (⟨false, 2752477189171048⟩, ⟨false, 63476758831835480⟩), (⟨false, 2822153448052859⟩, ⟨false, 63207950845532467⟩), (⟨false, 2890629043298529⟩, ⟨false, 62941308383534658⟩), (⟨false, 2957921703645779⟩, ⟨false, 62676810196799730⟩), (⟨false, 3024049447548349⟩, ⟨false, 62414455138065498⟩), (⟨false, 3089030133310310⟩, ⟨false, 62154204586907831⟩), (⟨false, 3152881841612998⟩, ⟨false, 61896036559747446⟩), (⟨false, 3215622107160311⟩, ⟨false, 61639930644796940⟩), (⟨false, 3277267476753654⟩, ⟨false, 61385866661421431⟩), (⟨false, 3337834786103098⟩, ⟨false, 61133824743614005⟩)]⟩,
      some ⟨⟨2963, 44800⟩, ⟨3659, 22400⟩, [(⟨false, 11905157987919249⟩, ⟨false, 44116985710125507⟩), (⟨false, 11932085996824482⟩, ⟨false, 42521265914033743⟩), (⟨false, 11936744912167815⟩, ⟨false, 40997592605542004⟩), (⟨false, 11921494435376491⟩, ⟨false, 39542098019315306⟩), (⟨false, 11888480190667322⟩, ⟨false, 38151160639770771⟩), (⟨false, 11839654447719993⟩, ⟨false, 36821391211556379⟩), (⟨false, 11776791153173402⟩, ⟨false, 35549578046035561⟩), (⟨false, 11701501664279635⟩, ⟨false, 34332702408966874⟩), (⟨false, 11615249923556822⟩, ⟨false, 33167927639428281⟩), (⟨false, 11519363984707545⟩, ⟨false, 32052582851600900⟩), (⟨false, 11415047895026635⟩, ⟨false, 30984152307662676⟩), (⟨false, 11303393275632363⟩, ⟨false, 29960265612463601⟩), (⟨false, 11185388796148334⟩, ⟨false, 28978688700559241⟩), (⟨false, 11061929199833037⟩, ⟨false, 28037315239117914⟩), (⟨false, 10933823558920901⟩, ⟨false, 27134158659293036⟩), (⟨false, 10801802824967570⟩, ⟨false, 26267344714575193⟩), (⟨false, 10666526733579114⟩, ⟨false, 25435104529836692⟩), (⟨false, 10528590117941712⟩, ⟨false, 24635768107354222⟩), (⟨false, 10388528681018364⟩, ⟨false, 23867758258481401⟩), (⟨false, 10246824272107634⟩, ⟨false, 23129584931856571⟩)]⟩,
      some ⟨⟨3659, 22400⟩, ⟨7, 25⟩, [(⟨false, 7195606431641478⟩, ⟨false, 6259538796729029⟩), (⟨false, 6600132691078461⟩, ⟨false, 5523242492964931⟩), (⟨false, 6049850613155411⟩, ⟨false, 4879362738172268⟩), (⟨false, 5542510092738831⟩, ⟨false, 4315446866391121⟩), (⟨false, 5075633864684187⟩, ⟨false, 3820845920132475⟩), (⟨false, 4646640068340194⟩, ⟨false, 3386434895070065⟩), (⟨false, 4252929831477988⟩, ⟨false, 3004379082967668⟩), (⟨false, 3890401897056413⟩, ⟨false, 2667938520758454⟩), (⟨false, 3556798462984042⟩, ⟨false, 2371303997474039⟩), (⟨false, 3252324515636377⟩, ⟨false, 2109459245030312⟩), (⟨false, 2974373592104372⟩, ⟨false, 1878064895317902⟩), (⟨false, 2720581636195395⟩, ⟨false, 1673360566136422⟩), (⟨false, 2488802768911793⟩, ⟨false, 1492082075691870⟩), (⟨false, 2276200021291191⟩, ⟨false, 1331391306601567⟩), (⟨false, 2082196861596030⟩, ⟨false, 1188816667374097⟩), (⟨false, 1905123977956613⟩, ⟨false, 1062202449725468⟩), (⟨false, 1743443138947717⟩, ⟨false, 949665668068133⟩), (⟨false, 1595554174978402⟩, ⟨false, 849559204572611⟩), (⟨false, 1460133824622504⟩, ⟨false, 760440278677852⟩), (⟨false, 1336507595082731⟩, ⟨false, 681043421385154⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨739, 1024⟩, [⟨false, 393670187314480⟩, ⟨false, 298261849979228⟩, ⟨false, 226711801377339⟩, ⟨false, 172863381835850⟩, ⟨false, 132200758215045⟩, ⟨false, 101396607883000⟩, ⟨false, 77989010647648⟩, ⟨false, 60149236625352⟩, ⟨false, 46513920357525⟩, ⟨false, 36063137909650⟩, ⟨false, 28031406465592⟩, ⟨false, 21842428152254⟩, ⟨false, 17061046805528⟩, ⟨false, 13357742311053⟩, ⟨false, 10482297217210⟩, ⟨false, 8244200921183⟩, ⟨false, 6498021682477⟩, ⟨false, 5132454455723⟩, ⟨false, 4062097505512⟩, ⟨false, 3221261033999⟩]⟩,
      some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8941545421479333⟩, ⟨false, 8525725886592907⟩, ⟨false, 8145344172083320⟩, ⟨false, 7796400436328003⟩, ⟨false, 7475432134774064⟩, ⟨false, 7179285798206215⟩, ⟨false, 6905320332419114⟩, ⟨false, 6651235525592357⟩, ⟨false, 6415044167116120⟩, ⟨false, 6195115842197062⟩, ⟨false, 5989757786509009⟩, ⟨false, 5797606995244725⟩, ⟨false, 5617459125832486⟩, ⟨false, 5448247079057528⟩, ⟨false, 5289022787353921⟩, ⟨false, 5138948202978046⟩, ⟨false, 4997415889336483⟩, ⟨false, 4863602353467688⟩, ⟨false, 4736901103984707⟩, ⟨false, 4616766410890514⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S21C6_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C6 = true :=
  checkHCellSpec_of_chunks prawitzN20S21C6_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C6.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C6_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C6.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C6_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 2 prawitzN20S21C6.lowPanels).trans
      (congr (congrArg List.append prawitzN20S21C6_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S21C6.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 0 prawitzN20S21C6.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C6_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val 1 prawitzN20S21C6.highPanels).trans
      (congr (congrArg List.append prawitzN20S21C6_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨291, 200⟩ prawitzN20S21C6.hHi prawitzN20S21C6.c ⟨⟨false, 35910492534586787⟩, ⟨false, 35910492534586788⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S21C6.highPanels = []))))))
    prawitzN20S21C6_fin

theorem prawitzN20S21C6_ok :
    checkHCellSpec [20] ⟨281, 200⟩ ⟨291, 200⟩ ⟨862863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S21C6 = true :=
  checkHCellSpec_of_cons prawitzN20S21C6_20To39_ok

theorem prawitzN20Strip21_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip21 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip21_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip21 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip21_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S21C0, prawitzN20S21C1, prawitzN20S21C2, prawitzN20S21C3, prawitzN20S21C4, prawitzN20S21C5, prawitzN20S21C6] at hcell
  cases hcell with
  | head => exact prawitzN20S21C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S21C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S21C2_20To39_ok
      | tail _ hcell =>
        cases hcell with
        | head => exact prawitzN20S21C3_20To39_ok
        | tail _ hcell =>
          cases hcell with
          | head => exact prawitzN20S21C4_20To39_ok
          | tail _ hcell =>
            cases hcell with
            | head => exact prawitzN20S21C5_20To39_ok
            | tail _ hcell =>
              cases hcell with
              | head => exact prawitzN20S21C6_20To39_ok
              | tail _ hcell =>
                nomatch hcell

theorem prawitzN20Strip21_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip21 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip21_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip21 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip21_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S21C0, prawitzN20S21C1, prawitzN20S21C2, prawitzN20S21C3, prawitzN20S21C4, prawitzN20S21C5, prawitzN20S21C6] at hcell
  cases hcell with
  | head => exact prawitzN20S21C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S21C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S21C2_ok
      | tail _ hcell =>
        cases hcell with
        | head => exact prawitzN20S21C3_ok
        | tail _ hcell =>
          cases hcell with
          | head => exact prawitzN20S21C4_ok
          | tail _ hcell =>
            cases hcell with
            | head => exact prawitzN20S21C5_ok
            | tail _ hcell =>
              cases hcell with
              | head => exact prawitzN20S21C6_ok
              | tail _ hcell =>
                nomatch hcell

end BerryEsseen
