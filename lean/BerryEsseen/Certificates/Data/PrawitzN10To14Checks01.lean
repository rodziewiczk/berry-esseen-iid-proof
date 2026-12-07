module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN10To14

/-!
# Kernel Verification Slice `PrawitzN10To14Checks01` for n = 10..14 on [71/50, 15/8]

Verifies strips `prawitzN10To14Strip06` through `prawitzN10To14Strip13` (`8` cells,
`627` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN10To14S06C0_jsq :
    cellJsquareDI ⟨1463, 1000⟩ prawitzN10To14S06C0.zetaLo = some ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S06C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1728282798412233⟩, ⟨false, 78001215311599238⟩), (⟨false, 1881084906555334⟩, ⟨false, 77542892936497289⟩), (⟨false, 2030528966478443⟩, ⟨false, 77089530723038346⟩), (⟨false, 2176681397666783⟩, ⟨false, 76641064071774818⟩), (⟨false, 2319607351664589⟩, ⟨false, 76197429302915483⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S06C0.lowPanels =
      [some ⟨⟨2711, 35840⟩, ⟨6077, 35840⟩, [(⟨false, 11213036906185295⟩, ⟨false, 58873920747872129⟩), (⟨false, 11667655017544310⟩, ⟨false, 56211231411770447⟩), (⟨false, 12045640471629513⟩, ⟨false, 53692054575048733⟩), (⟨false, 12354916186574510⟩, ⟨false, 51307561516841732⟩), (⟨false, 12602658435752688⟩, ⟨false, 49049519626260361⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S06C0.lowPanels =
      [some ⟨⟨6077, 35840⟩, ⟨5189, 17920⟩, [(⟨false, 17023944290967616⟩, ⟨false, 21808364757683150⟩), (⟨false, 15899423916896593⟩, ⟨false, 18782380094629982⟩), (⟨false, 14760684065854293⟩, ⟨false, 16208869027270254⟩), (⟨false, 13639310648571399⟩, ⟨false, 14015032257165047⟩), (⟨false, 12556411443239739⟩, ⟨false, 12140585834201698⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S06C0.lowPanels =
      [some ⟨⟨5189, 17920⟩, ⟨3, 10⟩, [(⟨false, 982139035822642⟩, ⟨false, 523943191108734⟩), (⟨false, 820796348782191⟩, ⟨false, 394279800482894⟩), (⟨false, 680346487795912⟩, ⟨false, 296719276998874⟩), (⟨false, 560061524252878⟩, ⟨false, 223310142565578⟩), (⟨false, 458355188150225⟩, ⟨false, 168071138209915⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S06C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨23429, 40960⟩, [⟨false, 4319739479632049⟩, ⟨false, 3001160080314680⟩, ⟨false, 2096482769783105⟩, ⟨false, 1472114720998823⟩, ⟨false, 1038747677433299⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S06C0.highPanels =
      [some ⟨⟨23429, 40960⟩, ⟨1725, 2048⟩, [⟨false, 8974885616824162⟩, ⟨false, 7528225033225359⟩, ⟨false, 6363534039687119⟩, ⟨false, 5415955473265372⟩, ⟨false, 4637541714029150⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S06C0.highPanels =
      [some ⟨⟨1725, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10111047099319402⟩, ⟨false, 9783689920545120⟩, ⟨false, 9471547377097988⟩, ⟨false, 9173805893025594⟩, ⟨false, 8889828378640537⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S06C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨291, 200⟩ ⟨1463, 1000⟩ ⟨860697, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S06C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 1728282798412233⟩, ⟨false, 78001215311599238⟩), (⟨false, 1881084906555334⟩, ⟨false, 77542892936497289⟩), (⟨false, 2030528966478443⟩, ⟨false, 77089530723038346⟩), (⟨false, 2176681397666783⟩, ⟨false, 76641064071774818⟩), (⟨false, 2319607351664589⟩, ⟨false, 76197429302915483⟩)]⟩,
      some ⟨⟨2711, 35840⟩, ⟨6077, 35840⟩, [(⟨false, 11213036906185295⟩, ⟨false, 58873920747872129⟩), (⟨false, 11667655017544310⟩, ⟨false, 56211231411770447⟩), (⟨false, 12045640471629513⟩, ⟨false, 53692054575048733⟩), (⟨false, 12354916186574510⟩, ⟨false, 51307561516841732⟩), (⟨false, 12602658435752688⟩, ⟨false, 49049519626260361⟩)]⟩,
      some ⟨⟨6077, 35840⟩, ⟨5189, 17920⟩, [(⟨false, 17023944290967616⟩, ⟨false, 21808364757683150⟩), (⟨false, 15899423916896593⟩, ⟨false, 18782380094629982⟩), (⟨false, 14760684065854293⟩, ⟨false, 16208869027270254⟩), (⟨false, 13639310648571399⟩, ⟨false, 14015032257165047⟩), (⟨false, 12556411443239739⟩, ⟨false, 12140585834201698⟩)]⟩,
      some ⟨⟨5189, 17920⟩, ⟨3, 10⟩, [(⟨false, 982139035822642⟩, ⟨false, 523943191108734⟩), (⟨false, 820796348782191⟩, ⟨false, 394279800482894⟩), (⟨false, 680346487795912⟩, ⟨false, 296719276998874⟩), (⟨false, 560061524252878⟩, ⟨false, 223310142565578⟩), (⟨false, 458355188150225⟩, ⟨false, 168071138209915⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨23429, 40960⟩, [⟨false, 4319739479632049⟩, ⟨false, 3001160080314680⟩, ⟨false, 2096482769783105⟩, ⟨false, 1472114720998823⟩, ⟨false, 1038747677433299⟩]⟩,
      some ⟨⟨23429, 40960⟩, ⟨1725, 2048⟩, [⟨false, 8974885616824162⟩, ⟨false, 7528225033225359⟩, ⟨false, 6363534039687119⟩, ⟨false, 5415955473265372⟩, ⟨false, 4637541714029150⟩]⟩,
      some ⟨⟨1725, 2048⟩, ⟨1023, 1024⟩, [⟨false, 10111047099319402⟩, ⟨false, 9783689920545120⟩, ⟨false, 9471547377097988⟩, ⟨false, 9173805893025594⟩, ⟨false, 8889828378640537⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S06C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨291, 200⟩ ⟨1463, 1000⟩ ⟨860697, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S06C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S06C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S06C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S06C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S06C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S06C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S06C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨1463, 1000⟩ prawitzN10To14S06C0.hHi prawitzN10To14S06C0.c ⟨⟨false, 44822054849177842⟩, ⟨false, 44822054849177843⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S06C0.highPanels = []))))))))
    prawitzN10To14S06C0_fin

theorem prawitzN10To14Strip06_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip06 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip06_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip06 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip06_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S06C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S06C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S07C0_jsq :
    cellJsquareDI ⟨147, 100⟩ prawitzN10To14S07C0.zetaLo = some ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S07C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 3909519358374304⟩, ⟨false, 99269805630644113⟩), (⟨false, 4220219237118747⟩, ⟨false, 98271377919032964⟩), (⟨false, 4518332770235030⟩, ⟨false, 97292061220469780⟩), (⟨false, 4804306592182525⟩, ⟨false, 96331317512774910⟩), (⟨false, 5078581841771277⟩, ⟨false, 95388840311762802⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S07C0.lowPanels =
      [some ⟨⟨1823, 17920⟩, ⟨2127, 8960⟩, [(⟨false, 20053103890673084⟩, ⟨false, 54501983393892924⟩), (⟨false, 19970206373722087⟩, ⟨false, 50328070520938988⟩), (⟨false, 19756539940905260⟩, ⟨false, 46540896560561001⟩), (⟨false, 19441815839806295⟩, ⟨false, 43098699675535762⟩), (⟨false, 19050245937529212⟩, ⟨false, 39964744674940386⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S07C0.lowPanels =
      [some ⟨⟨2127, 8960⟩, ⟨3, 10⟩, [(⟨false, 7415341272353399⟩, ⟨false, 5440661498051454⟩), (⟨false, 6510352573548563⟩, ⟨false, 4336579391535115⟩), (⟨false, 5673785578027366⟩, ⟨false, 3459735401879671⟩), (⟨false, 4914859574110737⟩, ⟨false, 2762691848350340⟩), (⟨false, 4236086862129937⟩, ⟨false, 2208054051623155⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S07C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨81, 128⟩, [⟨false, 4872450131652615⟩, ⟨false, 3381214432810825⟩, ⟨false, 2360597376008675⟩, ⟨false, 1657898310359485⟩, ⟨false, 1171204866630985⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S07C0.highPanels =
      [some ⟨⟨81, 128⟩, ⟨1023, 1024⟩, [⟨false, 19293608640123303⟩, ⟨false, 17639262785483036⟩, ⟨false, 16235441545155427⟩, ⟨false, 15032776975901327⟩, ⟨false, 13993695206649975⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S07C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨1463, 1000⟩ ⟨147, 100⟩ ⟨107351, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S07C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 3909519358374304⟩, ⟨false, 99269805630644113⟩), (⟨false, 4220219237118747⟩, ⟨false, 98271377919032964⟩), (⟨false, 4518332770235030⟩, ⟨false, 97292061220469780⟩), (⟨false, 4804306592182525⟩, ⟨false, 96331317512774910⟩), (⟨false, 5078581841771277⟩, ⟨false, 95388840311762802⟩)]⟩,
      some ⟨⟨1823, 17920⟩, ⟨2127, 8960⟩, [(⟨false, 20053103890673084⟩, ⟨false, 54501983393892924⟩), (⟨false, 19970206373722087⟩, ⟨false, 50328070520938988⟩), (⟨false, 19756539940905260⟩, ⟨false, 46540896560561001⟩), (⟨false, 19441815839806295⟩, ⟨false, 43098699675535762⟩), (⟨false, 19050245937529212⟩, ⟨false, 39964744674940386⟩)]⟩,
      some ⟨⟨2127, 8960⟩, ⟨3, 10⟩, [(⟨false, 7415341272353399⟩, ⟨false, 5440661498051454⟩), (⟨false, 6510352573548563⟩, ⟨false, 4336579391535115⟩), (⟨false, 5673785578027366⟩, ⟨false, 3459735401879671⟩), (⟨false, 4914859574110737⟩, ⟨false, 2762691848350340⟩), (⟨false, 4236086862129937⟩, ⟨false, 2208054051623155⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨81, 128⟩, [⟨false, 4872450131652615⟩, ⟨false, 3381214432810825⟩, ⟨false, 2360597376008675⟩, ⟨false, 1657898310359485⟩, ⟨false, 1171204866630985⟩]⟩,
      some ⟨⟨81, 128⟩, ⟨1023, 1024⟩, [⟨false, 19293608640123303⟩, ⟨false, 17639262785483036⟩, ⟨false, 16235441545155427⟩, ⟨false, 15032776975901327⟩, ⟨false, 13993695206649975⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S07C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨1463, 1000⟩ ⟨147, 100⟩ ⟨107351, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S07C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S07C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S07C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S07C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S07C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S07C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S07C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S07C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨147, 100⟩ prawitzN10To14S07C0.hHi prawitzN10To14S07C0.c ⟨⟨false, 45583596170518222⟩, ⟨false, 45583596170518224⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S07C0.highPanels = []))))))
    prawitzN10To14S07C0_fin

theorem prawitzN10To14Strip07_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip07 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip07_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip07 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip07_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S07C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S07C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S08C0_jsq :
    cellJsquareDI ⟨37, 25⟩ prawitzN10To14S08C0.zetaLo = some ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S08C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨111, 2240⟩, [(⟨false, 537584831878428⟩, ⟨false, 53175375861519902⟩), (⟨false, 588671967624609⟩, ⟨false, 53035111988442949⟩), (⟨false, 639289745335694⟩, ⟨false, 52895510050961330⟩), (⟨false, 689442141566441⟩, ⟨false, 52756566323951842⟩), (⟨false, 739133100168697⟩, ⟨false, 52618277105093096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S08C0.lowPanels =
      [some ⟨⟨111, 2240⟩, ⟨149, 1120⟩, [(⟨false, 7102254407908567⟩, ⟨false, 66540034632664743⟩), (⟨false, 7551564676765559⟩, ⟨false, 64784846625318646⟩), (⟨false, 7964448309318503⟩, ⟨false, 63088301773385224⟩), (⟨false, 8343154213698909⟩, ⟨false, 61448111988364866⟩), (⟨false, 8689800345749877⟩, ⟨false, 59862089287962204⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S08C0.lowPanels =
      [some ⟨⟨149, 1120⟩, ⟨7199, 35840⟩, [(⟨false, 10735402181993223⟩, ⟨false, 26956610860017959⟩), (⟨false, 10779277887217466⟩, ⟨false, 24698546858909725⟩), (⟨false, 10738478864522067⟩, ⟨false, 22639324360467610⟩), (⟨false, 10628080176170485⟩, ⟨false, 20760591254463659⟩), (⟨false, 10461026741605180⟩, ⟨false, 19045761881475938⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S08C0.lowPanels =
      [some ⟨⟨7199, 35840⟩, ⟨3, 10⟩, [(⟨false, 13248084611948707⟩, ⟨false, 12532998211957922⟩), (⟨false, 12012388277123785⟩, ⟨false, 10409568979621213⟩), (⟨false, 10822284948250442⟩, ⟨false, 8661046686212579⟩), (⟨false, 9700299397625168⟩, ⟨false, 7218432404095900⟩), (⟨false, 8658868318373043⟩, ⟨false, 6025942918938588⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S08C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨10379, 20480⟩, [⟨false, 4160549402815500⟩, ⟨false, 2920599607043678⟩, ⟨false, 2059387417603699⟩, ⟨false, 1458291649417698⟩, ⟨false, 1036774498949132⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S08C0.highPanels =
      [some ⟨⟨10379, 20480⟩, ⟨2889, 4096⟩, [⟨false, 2102092293688880⟩, ⟨false, 1471668948408570⟩, ⟨false, 1035839041408584⟩, ⟨false, 732877770037446⟩, ⟨false, 521132008763717⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S08C0.highPanels =
      [some ⟨⟨2889, 4096⟩, ⟨7743, 8192⟩, [⟨false, 17012366365033657⟩, ⟨false, 15672722829827785⟩, ⟨false, 14493313865007915⟩, ⟨false, 13450604044550669⟩, ⟨false, 12524953202944879⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S08C0.highPanels =
      [some ⟨⟨7743, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1696936846893480⟩, ⟨false, 1693439538212781⟩, ⟨false, 1689957830506965⟩, ⟨false, 1686491654182399⟩, ⟨false, 1683040939955896⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S08C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨147, 100⟩ ⟨37, 25⟩ ⟨21403, 25000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S08C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨111, 2240⟩, [(⟨false, 537584831878428⟩, ⟨false, 53175375861519902⟩), (⟨false, 588671967624609⟩, ⟨false, 53035111988442949⟩), (⟨false, 639289745335694⟩, ⟨false, 52895510050961330⟩), (⟨false, 689442141566441⟩, ⟨false, 52756566323951842⟩), (⟨false, 739133100168697⟩, ⟨false, 52618277105093096⟩)]⟩,
      some ⟨⟨111, 2240⟩, ⟨149, 1120⟩, [(⟨false, 7102254407908567⟩, ⟨false, 66540034632664743⟩), (⟨false, 7551564676765559⟩, ⟨false, 64784846625318646⟩), (⟨false, 7964448309318503⟩, ⟨false, 63088301773385224⟩), (⟨false, 8343154213698909⟩, ⟨false, 61448111988364866⟩), (⟨false, 8689800345749877⟩, ⟨false, 59862089287962204⟩)]⟩,
      some ⟨⟨149, 1120⟩, ⟨7199, 35840⟩, [(⟨false, 10735402181993223⟩, ⟨false, 26956610860017959⟩), (⟨false, 10779277887217466⟩, ⟨false, 24698546858909725⟩), (⟨false, 10738478864522067⟩, ⟨false, 22639324360467610⟩), (⟨false, 10628080176170485⟩, ⟨false, 20760591254463659⟩), (⟨false, 10461026741605180⟩, ⟨false, 19045761881475938⟩)]⟩,
      some ⟨⟨7199, 35840⟩, ⟨3, 10⟩, [(⟨false, 13248084611948707⟩, ⟨false, 12532998211957922⟩), (⟨false, 12012388277123785⟩, ⟨false, 10409568979621213⟩), (⟨false, 10822284948250442⟩, ⟨false, 8661046686212579⟩), (⟨false, 9700299397625168⟩, ⟨false, 7218432404095900⟩), (⟨false, 8658868318373043⟩, ⟨false, 6025942918938588⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨10379, 20480⟩, [⟨false, 4160549402815500⟩, ⟨false, 2920599607043678⟩, ⟨false, 2059387417603699⟩, ⟨false, 1458291649417698⟩, ⟨false, 1036774498949132⟩]⟩,
      some ⟨⟨10379, 20480⟩, ⟨2889, 4096⟩, [⟨false, 2102092293688880⟩, ⟨false, 1471668948408570⟩, ⟨false, 1035839041408584⟩, ⟨false, 732877770037446⟩, ⟨false, 521132008763717⟩]⟩,
      some ⟨⟨2889, 4096⟩, ⟨7743, 8192⟩, [⟨false, 17012366365033657⟩, ⟨false, 15672722829827785⟩, ⟨false, 14493313865007915⟩, ⟨false, 13450604044550669⟩, ⟨false, 12524953202944879⟩]⟩,
      some ⟨⟨7743, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1696936846893480⟩, ⟨false, 1693439538212781⟩, ⟨false, 1689957830506965⟩, ⟨false, 1686491654182399⟩, ⟨false, 1683040939955896⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S08C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨147, 100⟩ ⟨37, 25⟩ ⟨21403, 25000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S08C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S08C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S08C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S08C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨37, 25⟩ prawitzN10To14S08C0.hHi prawitzN10To14S08C0.c ⟨⟨false, 46675980535979413⟩, ⟨false, 46675980535979414⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S08C0.highPanels = []))))))))))
    prawitzN10To14S08C0_fin

theorem prawitzN10To14Strip08_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip08 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip08_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip08 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip08_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S08C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S08C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S09C0_jsq :
    cellJsquareDI ⟨149, 100⟩ prawitzN10To14S09C0.zetaLo = some ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S09C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨631, 8960⟩, [(⟨false, 1467507937227647⟩, ⟨false, 73304938276099361⟩), (⟨false, 1599490236973018⟩, ⟨false, 72927942160543137⟩), (⟨false, 1728968625361169⟩, ⟨false, 72554496610621362⟩), (⟨false, 1855986001450043⟩, ⟨false, 72184561450669670⟩), (⟨false, 1980584554153745⟩, ⟨false, 71818097001513255⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S09C0.lowPanels =
      [some ⟨⟨631, 8960⟩, ⟨6077, 35840⟩, [(⟨false, 11948776715016397⟩, ⟨false, 63570180695977812⟩), (⟨false, 12447307016618478⟩, ⟨false, 60826181092483115⟩), (⟨false, 12865421978626274⟩, ⟨false, 58227104177739612⟩), (⟨false, 13211343197779716⟩, ⟨false, 55764096265197297⟩), (⟨false, 13492520901041453⟩, ⟨false, 53428900255441735⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S09C0.lowPanels =
      [some ⟨⟨6077, 35840⟩, ⟨5189, 17920⟩, [(⟨false, 17681763112224447⟩, ⟨false, 21808346924047163⟩), (⟨false, 16522098306991461⟩, ⟨false, 18782355441537907⟩), (⟨false, 15346031419814346⟩, ⟨false, 16208836906981151⟩), (⟨false, 14186513091539708⟩, ⟨false, 14014992218012764⟩), (⟨false, 13065644456663236⟩, ⟨false, 12140537622320106⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S09C0.lowPanels =
      [some ⟨⟨5189, 17920⟩, ⟨3, 10⟩, [(⟨false, 1025479252541415⟩, ⟨false, 523943191108734⟩), (⟨false, 858345112543598⟩, ⟨false, 394279800482894⟩), (⟨false, 712579029602390⟩, ⟨false, 296719276998874⟩), (⟨false, 587514683549425⟩, ⟨false, 223310142565578⟩), (⟨false, 481580556306823⟩, ⟨false, 168071138209915⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S09C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨12003, 20480⟩, [⟨false, 4779864658146147⟩, ⟨false, 3330005068543587⟩, ⟨false, 2331762934506933⟩, ⟨false, 1640803374120622⟩, ⟨false, 1160039496088333⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S09C0.highPanels =
      [some ⟨⟨12003, 20480⟩, ⟨1657, 2048⟩, [⟨false, 7469437509662242⟩, ⟨false, 6150911789731278⟩, ⟨false, 5097307147113356⟩, ⟨false, 4248665515857700⟩, ⟨false, 3559989135670678⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S09C0.highPanels =
      [some ⟨⟨1657, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13713811547162478⟩, ⟨false, 13190623029666920⟩, ⟨false, 12698059372262690⟩, ⟨false, 12234023660802998⟩, ⟨false, 11796575094639432⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S09C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨37, 25⟩ ⟨149, 100⟩ ⟨213361, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S09C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨631, 8960⟩, [(⟨false, 1467507937227647⟩, ⟨false, 73304938276099361⟩), (⟨false, 1599490236973018⟩, ⟨false, 72927942160543137⟩), (⟨false, 1728968625361169⟩, ⟨false, 72554496610621362⟩), (⟨false, 1855986001450043⟩, ⟨false, 72184561450669670⟩), (⟨false, 1980584554153745⟩, ⟨false, 71818097001513255⟩)]⟩,
      some ⟨⟨631, 8960⟩, ⟨6077, 35840⟩, [(⟨false, 11948776715016397⟩, ⟨false, 63570180695977812⟩), (⟨false, 12447307016618478⟩, ⟨false, 60826181092483115⟩), (⟨false, 12865421978626274⟩, ⟨false, 58227104177739612⟩), (⟨false, 13211343197779716⟩, ⟨false, 55764096265197297⟩), (⟨false, 13492520901041453⟩, ⟨false, 53428900255441735⟩)]⟩,
      some ⟨⟨6077, 35840⟩, ⟨5189, 17920⟩, [(⟨false, 17681763112224447⟩, ⟨false, 21808346924047163⟩), (⟨false, 16522098306991461⟩, ⟨false, 18782355441537907⟩), (⟨false, 15346031419814346⟩, ⟨false, 16208836906981151⟩), (⟨false, 14186513091539708⟩, ⟨false, 14014992218012764⟩), (⟨false, 13065644456663236⟩, ⟨false, 12140537622320106⟩)]⟩,
      some ⟨⟨5189, 17920⟩, ⟨3, 10⟩, [(⟨false, 1025479252541415⟩, ⟨false, 523943191108734⟩), (⟨false, 858345112543598⟩, ⟨false, 394279800482894⟩), (⟨false, 712579029602390⟩, ⟨false, 296719276998874⟩), (⟨false, 587514683549425⟩, ⟨false, 223310142565578⟩), (⟨false, 481580556306823⟩, ⟨false, 168071138209915⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨12003, 20480⟩, [⟨false, 4779864658146147⟩, ⟨false, 3330005068543587⟩, ⟨false, 2331762934506933⟩, ⟨false, 1640803374120622⟩, ⟨false, 1160039496088333⟩]⟩,
      some ⟨⟨12003, 20480⟩, ⟨1657, 2048⟩, [⟨false, 7469437509662242⟩, ⟨false, 6150911789731278⟩, ⟨false, 5097307147113356⟩, ⟨false, 4248665515857700⟩, ⟨false, 3559989135670678⟩]⟩,
      some ⟨⟨1657, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13713811547162478⟩, ⟨false, 13190623029666920⟩, ⟨false, 12698059372262690⟩, ⟨false, 12234023660802998⟩, ⟨false, 11796575094639432⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S09C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨37, 25⟩ ⟨149, 100⟩ ⟨213361, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S09C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S09C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S09C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S09C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S09C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S09C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S09C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨149, 100⟩ prawitzN10To14S09C0.hHi prawitzN10To14S09C0.c ⟨⟨false, 47773651264313288⟩, ⟨false, 47773651264313289⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S09C0.highPanels = []))))))))
    prawitzN10To14S09C0_fin

theorem prawitzN10To14Strip09_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip09 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip09_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip09 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip09_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S09C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S09C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S10C0_jsq :
    cellJsquareDI ⟨3, 2⟩ prawitzN10To14S10C0.zetaLo = some ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S10C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2180518739010332⟩, ⟨false, 82553734733826109⟩), (⟨false, 2369819335867455⟩, ⟨false, 82005006091538579⟩), (⟨false, 2554354997516367⟩, ⟨false, 81463033907232168⟩), (⟨false, 2734233277168129⟩, ⟨false, 80927717898875195⟩), (⟨false, 2909559387588607⟩, ⟨false, 80398959412905108⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S10C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨195, 1024⟩, [(⟨false, 14976430323280519⟩, ⟨false, 61293889754220195⟩), (⟨false, 15399439414052307⟩, ⟨false, 58022487841365141⟩), (⟨false, 15714825426212181⟩, ⟨false, 54963240312083856⟩), (⟨false, 15936732772373757⟩, ⟨false, 52100230214796789⟩), (⟨false, 16077637332042766⟩, ⟨false, 49418859140293526⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S10C0.lowPanels =
      [some ⟨⟨195, 1024⟩, ⟨3, 10⟩, [(⟨false, 15436607855628807⟩, ⟨false, 15361240445333324⟩), (⟨false, 14124067740272900⟩, ⟨false, 12904913642397109⟩), (⟨false, 12844096994710418⟩, ⟨false, 10862725981575477⟩), (⟨false, 11623640293734017⟩, ⟨false, 9161049312471437⟩), (⟨false, 10478621646410992⟩, ⟨false, 7740018030155061⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S10C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨387, 640⟩, [⟨false, 5091082843280266⟩, ⟨false, 3549646892224919⟩, ⟨false, 2487426745264649⟩, ⟨false, 1751698517236714⟩, ⟨false, 1239522751626246⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S10C0.highPanels =
      [some ⟨⟨387, 640⟩, ⟨7215, 8192⟩, [⟨false, 14740687290816692⟩, ⟨false, 13009870735720931⟩, ⟨false, 11558066532161012⟩, ⟨false, 10329243282653544⟩, ⟨false, 9280278535658595⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S10C0.highPanels =
      [some ⟨⟨7215, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7150013772473465⟩, ⟨false, 7053943709682274⟩, ⟨false, 6959871201927242⟩, ⟨false, 6867749214857404⟩, ⟨false, 6777531897716698⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S10C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨149, 100⟩ ⟨3, 2⟩ ⟨850781, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S10C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2180518739010332⟩, ⟨false, 82553734733826109⟩), (⟨false, 2369819335867455⟩, ⟨false, 82005006091538579⟩), (⟨false, 2554354997516367⟩, ⟨false, 81463033907232168⟩), (⟨false, 2734233277168129⟩, ⟨false, 80927717898875195⟩), (⟨false, 2909559387588607⟩, ⟨false, 80398959412905108⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨195, 1024⟩, [(⟨false, 14976430323280519⟩, ⟨false, 61293889754220195⟩), (⟨false, 15399439414052307⟩, ⟨false, 58022487841365141⟩), (⟨false, 15714825426212181⟩, ⟨false, 54963240312083856⟩), (⟨false, 15936732772373757⟩, ⟨false, 52100230214796789⟩), (⟨false, 16077637332042766⟩, ⟨false, 49418859140293526⟩)]⟩,
      some ⟨⟨195, 1024⟩, ⟨3, 10⟩, [(⟨false, 15436607855628807⟩, ⟨false, 15361240445333324⟩), (⟨false, 14124067740272900⟩, ⟨false, 12904913642397109⟩), (⟨false, 12844096994710418⟩, ⟨false, 10862725981575477⟩), (⟨false, 11623640293734017⟩, ⟨false, 9161049312471437⟩), (⟨false, 10478621646410992⟩, ⟨false, 7740018030155061⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨387, 640⟩, [⟨false, 5091082843280266⟩, ⟨false, 3549646892224919⟩, ⟨false, 2487426745264649⟩, ⟨false, 1751698517236714⟩, ⟨false, 1239522751626246⟩]⟩,
      some ⟨⟨387, 640⟩, ⟨7215, 8192⟩, [⟨false, 14740687290816692⟩, ⟨false, 13009870735720931⟩, ⟨false, 11558066532161012⟩, ⟨false, 10329243282653544⟩, ⟨false, 9280278535658595⟩]⟩,
      some ⟨⟨7215, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7150013772473465⟩, ⟨false, 7053943709682274⟩, ⟨false, 6959871201927242⟩, ⟨false, 6867749214857404⟩, ⟨false, 6777531897716698⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S10C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨149, 100⟩ ⟨3, 2⟩ ⟨850781, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S10C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S10C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S10C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S10C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S10C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S10C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S10C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨3, 2⟩ prawitzN10To14S10C0.hHi prawitzN10To14S10C0.c ⟨⟨false, 48876560032448288⟩, ⟨false, 48876560032448289⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S10C0.highPanels = []))))))))
    prawitzN10To14S10C0_fin

theorem prawitzN10To14Strip10_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip10 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip10_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip10 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip10_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S10C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S10C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S11C0_jsq :
    cellJsquareDI ⟨151, 100⟩ prawitzN10To14S11C0.zetaLo = some ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S11C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 3951749565388503⟩, ⟨false, 99583215109222368⟩), (⟨false, 4268365835627547⟩, ⟨false, 98609588534140578⟩), (⟨false, 4572599932150826⟩, ⟨false, 97654106377233647⟩), (⟨false, 4864877017897364⟩, ⟨false, 96716215615957958⟩), (⟨false, 5145611427170232⟩, ⟨false, 95795556419034694⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S11C0.lowPanels =
      [some ⟨⟨1823, 17920⟩, ⟨963, 3584⟩, [(⟨false, 25196644040407477⟩, ⟨false, 59599050361262543⟩), (⟨false, 24751117365274158⟩, ⟨false, 54745887567905382⟩), (⟨false, 24177657668759431⟩, ⟨false, 50394368376084905⟩), (⟨false, 23515644280437007⟩, ⟨false, 46481924018396706⟩), (⟨false, 22795389308819872⟩, ⟨false, 42954855728263435⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S11C0.lowPanels =
      [some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 3553663781839056⟩, ⟨false, 2121962886793677⟩), (⟨false, 3058767341781784⟩, ⟨false, 1645962006852801⟩), (⟨false, 2611769028219601⟩, ⟨false, 1277083575785390⟩), (⟨false, 2215232552446485⟩, ⟨false, 991142852910160⟩), (⟨false, 1868312387039119⟩, ⟨false, 769432471572942⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S11C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨81, 128⟩, [⟨false, 5870077642821132⟩, ⟨false, 4131873293103585⟩, ⟨false, 2923870469068958⟩, ⟨false, 2079973345876545⟩, ⟨false, 1487363022844766⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S11C0.highPanels =
      [some ⟨⟨81, 128⟩, ⟨1023, 1024⟩, [⟨false, 20062844950065933⟩, ⟨false, 18353735972629963⟩, ⟨false, 16900488303442172⟩, ⟨false, 15653267352472575⟩, ⟨false, 14574313237513804⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S11C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨3, 2⟩ ⟨151, 100⟩ ⟨848129, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S11C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 3951749565388503⟩, ⟨false, 99583215109222368⟩), (⟨false, 4268365835627547⟩, ⟨false, 98609588534140578⟩), (⟨false, 4572599932150826⟩, ⟨false, 97654106377233647⟩), (⟨false, 4864877017897364⟩, ⟨false, 96716215615957958⟩), (⟨false, 5145611427170232⟩, ⟨false, 95795556419034694⟩)]⟩,
      some ⟨⟨1823, 17920⟩, ⟨963, 3584⟩, [(⟨false, 25196644040407477⟩, ⟨false, 59599050361262543⟩), (⟨false, 24751117365274158⟩, ⟨false, 54745887567905382⟩), (⟨false, 24177657668759431⟩, ⟨false, 50394368376084905⟩), (⟨false, 23515644280437007⟩, ⟨false, 46481924018396706⟩), (⟨false, 22795389308819872⟩, ⟨false, 42954855728263435⟩)]⟩,
      some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 3553663781839056⟩, ⟨false, 2121962886793677⟩), (⟨false, 3058767341781784⟩, ⟨false, 1645962006852801⟩), (⟨false, 2611769028219601⟩, ⟨false, 1277083575785390⟩), (⟨false, 2215232552446485⟩, ⟨false, 991142852910160⟩), (⟨false, 1868312387039119⟩, ⟨false, 769432471572942⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨81, 128⟩, [⟨false, 5870077642821132⟩, ⟨false, 4131873293103585⟩, ⟨false, 2923870469068958⟩, ⟨false, 2079973345876545⟩, ⟨false, 1487363022844766⟩]⟩,
      some ⟨⟨81, 128⟩, ⟨1023, 1024⟩, [⟨false, 20062844950065933⟩, ⟨false, 18353735972629963⟩, ⟨false, 16900488303442172⟩, ⟨false, 15653267352472575⟩, ⟨false, 14574313237513804⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S11C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨3, 2⟩ ⟨151, 100⟩ ⟨848129, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S11C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S11C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S11C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S11C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S11C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S11C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S11C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S11C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S11C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S11C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S11C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S11C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S11C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨151, 100⟩ prawitzN10To14S11C0.hHi prawitzN10To14S11C0.c ⟨⟨false, 49984822140028862⟩, ⟨false, 49984822140028863⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S11C0.highPanels = []))))))
    prawitzN10To14S11C0_fin

theorem prawitzN10To14Strip11_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip11 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip11_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip11 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip11_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S11C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S11C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S12C0_jsq :
    cellJsquareDI ⟨38, 25⟩ prawitzN10To14S12C0.zetaLo = some ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S12C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S12C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 6470789586903646⟩, ⟨false, 114018250548286512⟩), (⟨false, 6935093078207501⟩, ⟨false, 112481294226816612⟩), (⟨false, 7372497667066044⟩, ⟨false, 110984734407276955⟩), (⟨false, 7784354195162662⟩, ⟨false, 109527129834088152⟩), (⟨false, 8171936250254626⟩, ⟨false, 108107265861575494⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S12C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S12C0.lowPanels =
      [some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 26759436517590719⟩, ⟨false, 47291524521400851⟩), (⟨false, 25665728969517096⟩, ⟨false, 42525924136166055⟩), (⟨false, 24504820678580909⟩, ⟨false, 38346773913761665⟩), (⟨false, 23318416128567748⟩, ⟨false, 34668218710081388⟩), (⟨false, 22135621836703886⟩, ⟨false, 31418716845402659⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S12C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S12C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨161, 256⟩, [⟨false, 6013132317452833⟩, ⟨false, 4239402967541089⟩, ⟨false, 3004057215840192⟩, ⟨false, 2139424774893458⟩, ⟨false, 1531256086475632⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S12C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S12C0.highPanels =
      [some ⟨⟨161, 256⟩, ⟨1023, 1024⟩, [⟨false, 20882091538228898⟩, ⟨false, 19132622816072928⟩, ⟨false, 17643672187231554⟩, ⟨false, 16365135522067341⟩, ⟨false, 15258354174055857⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S12C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨151, 100⟩ ⟨38, 25⟩ ⟨84549, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S12C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 6470789586903646⟩, ⟨false, 114018250548286512⟩), (⟨false, 6935093078207501⟩, ⟨false, 112481294226816612⟩), (⟨false, 7372497667066044⟩, ⟨false, 110984734407276955⟩), (⟨false, 7784354195162662⟩, ⟨false, 109527129834088152⟩), (⟨false, 8171936250254626⟩, ⟨false, 108107265861575494⟩)]⟩,
      some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 26759436517590719⟩, ⟨false, 47291524521400851⟩), (⟨false, 25665728969517096⟩, ⟨false, 42525924136166055⟩), (⟨false, 24504820678580909⟩, ⟨false, 38346773913761665⟩), (⟨false, 23318416128567748⟩, ⟨false, 34668218710081388⟩), (⟨false, 22135621836703886⟩, ⟨false, 31418716845402659⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨161, 256⟩, [⟨false, 6013132317452833⟩, ⟨false, 4239402967541089⟩, ⟨false, 3004057215840192⟩, ⟨false, 2139424774893458⟩, ⟨false, 1531256086475632⟩]⟩,
      some ⟨⟨161, 256⟩, ⟨1023, 1024⟩, [⟨false, 20882091538228898⟩, ⟨false, 19132622816072928⟩, ⟨false, 17643672187231554⟩, ⟨false, 16365135522067341⟩, ⟨false, 15258354174055857⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S12C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨151, 100⟩ ⟨38, 25⟩ ⟨84549, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S12C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S12C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S12C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S12C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S12C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S12C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S12C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S12C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S12C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S12C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S12C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨38, 25⟩ prawitzN10To14S12C0.hHi prawitzN10To14S12C0.c ⟨⟨false, 51098334883398254⟩, ⟨false, 51098334883398255⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S12C0.highPanels = []))))))
    prawitzN10To14S12C0_fin

theorem prawitzN10To14Strip12_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip12 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip12_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip12 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip12_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S12C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S12C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S13C0_jsq :
    cellJsquareDI ⟨153, 100⟩ prawitzN10To14S13C0.zetaLo = some ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S13C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S13C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨149, 1120⟩, [(⟨false, 8014698753788867⟩, ⟨false, 120325337656502819⟩), (⟨false, 8553257491709550⟩, ⟨false, 118470034386602242⟩), (⟨false, 9054640881805848⟩, ⟨false, 116671253427771333⟩), (⟨false, 9521043043787561⟩, ⟨false, 114926735203955833⟩), (⟨false, 9954522382831219⟩, ⟨false, 113234488342098204⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S13C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S13C0.lowPanels =
      [some ⟨⟨149, 1120⟩, ⟨3, 10⟩, [(⟨false, 25725228529336982⟩, ⟨false, 40988473055477250⟩), (⟨false, 24554022497014502⟩, ⟨false, 36541483209327173⟩), (⟨false, 23323787563345670⟩, ⟨false, 32664757412967717⟩), (⟨false, 22076083184964688⟩, ⟨false, 29273264131044104⟩), (⟨false, 20839756846282488⟩, ⟨false, 26296244813243887⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S13C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S13C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨321, 512⟩, [⟨false, 6185242523569165⟩, ⟨false, 4368427116750271⟩, ⟨false, 3100246868482259⟩, ⟨false, 2210873002788129⟩, ⟨false, 1584210217430012⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S13C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S13C0.highPanels =
      [some ⟨⟨321, 512⟩, ⟨1023, 1024⟩, [⟨false, 21691520274441257⟩, ⟨false, 19908889272083775⟩, ⟨false, 18389025173764924⟩, ⟨false, 17082570923815923⟩, ⟨false, 15950331095287862⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S13C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨38, 25⟩ ⟨153, 100⟩ ⟨842863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S13C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨149, 1120⟩, [(⟨false, 8014698753788867⟩, ⟨false, 120325337656502819⟩), (⟨false, 8553257491709550⟩, ⟨false, 118470034386602242⟩), (⟨false, 9054640881805848⟩, ⟨false, 116671253427771333⟩), (⟨false, 9521043043787561⟩, ⟨false, 114926735203955833⟩), (⟨false, 9954522382831219⟩, ⟨false, 113234488342098204⟩)]⟩,
      some ⟨⟨149, 1120⟩, ⟨3, 10⟩, [(⟨false, 25725228529336982⟩, ⟨false, 40988473055477250⟩), (⟨false, 24554022497014502⟩, ⟨false, 36541483209327173⟩), (⟨false, 23323787563345670⟩, ⟨false, 32664757412967717⟩), (⟨false, 22076083184964688⟩, ⟨false, 29273264131044104⟩), (⟨false, 20839756846282488⟩, ⟨false, 26296244813243887⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨321, 512⟩, [⟨false, 6185242523569165⟩, ⟨false, 4368427116750271⟩, ⟨false, 3100246868482259⟩, ⟨false, 2210873002788129⟩, ⟨false, 1584210217430012⟩]⟩,
      some ⟨⟨321, 512⟩, ⟨1023, 1024⟩, [⟨false, 21691520274441257⟩, ⟨false, 19908889272083775⟩, ⟨false, 18389025173764924⟩, ⟨false, 17082570923815923⟩, ⟨false, 15950331095287862⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S13C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨38, 25⟩ ⟨153, 100⟩ ⟨842863, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S13C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S13C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S13C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S13C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S13C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S13C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S13C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨153, 100⟩ prawitzN10To14S13C0.hHi prawitzN10To14S13C0.c ⟨⟨false, 52217158841183618⟩, ⟨false, 52217158841183619⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S13C0.highPanels = []))))))
    prawitzN10To14S13C0_fin

theorem prawitzN10To14Strip13_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip13 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip13_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip13 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip13_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S13C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S13C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
