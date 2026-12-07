module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN10To14

/-!
# Kernel Verification Slice `PrawitzN10To14Checks02` for n = 10..14 on [71/50, 15/8]

Verifies strips `prawitzN10To14Strip14` through `prawitzN10To14Strip22` (`9` cells,
`693` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN10To14S14C0_jsq :
    cellJsquareDI ⟨309, 200⟩ prawitzN10To14S14C0.zetaLo = some ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S14C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨701, 17920⟩, [(⟨false, 283783266291278⟩, ⟨false, 42406621151708750⟩), (⟨false, 311321464261720⟩, ⟨false, 42337873552234539⟩), (⟨false, 338710044914005⟩, ⟨false, 42269323693138066⟩), (⟨false, 365949778893610⟩, ⟨false, 42200970895595892⟩), (⟨false, 393041432995744⟩, ⟨false, 42132814483322636⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S14C0.lowPanels =
      [some ⟨⟨701, 17920⟩, ⟨601, 5120⟩, [(⟨false, 5558063130865983⟩, ⟨false, 68223442211048368⟩), (⟨false, 5959745036977126⟩, ⟨false, 66905728942570454⟩), (⟨false, 6338356599142074⟩, ⟨false, 65621380008787870⟩), (⟨false, 6694963946726681⟩, ⟨false, 64369401401502261⟩), (⟨false, 7030585778099026⟩, ⟨false, 63148840186349374⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S14C0.lowPanels =
      [some ⟨⟨601, 5120⟩, ⟨7199, 35840⟩, [(⟨false, 13551633989758479⟩, ⟨false, 37385013303412872⟩), (⟨false, 13736054034738644⟩, ⟨false, 34660665737649510⟩), (⟨false, 13815383894656866⟩, ⟨false, 32152172268358192⟩), (⟨false, 13806117756655696⟩, ⟨false, 29841101631461915⟩), (⟨false, 13722589862949649⟩, ⟨false, 27710697116195535⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S14C0.lowPanels =
      [some ⟨⟨7199, 35840⟩, ⟨963, 3584⟩, [(⟨false, 10799987859470731⟩, ⟨false, 11157847909654682⟩), (⟨false, 10052000052324429⟩, ⟨false, 9441177357436953⟩), (⟨false, 9285495642717334⟩, ⟨false, 7994796624672146⟩), (⟨false, 8524256327387195⟩, ⟨false, 6775157880365008⟩), (⟨false, 7784903417302794⟩, ⟨false, 5745887824392970⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_low4 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S14C0.lowPanels =
      [some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 3733841430411748⟩, ⟨false, 2121811973619623⟩), (⟨false, 3218868068139496⟩, ⟨false, 1645807645138433⟩), (⟨false, 2752752459077136⟩, ⟨false, 1276929022487797⟩), (⟨false, 2338435730946234⟩, ⟨false, 990990850256543⟩), (⟨false, 1975272288680777⟩, ⟨false, 769285236841514⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S14C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨7727, 16384⟩, [⟨false, 4989985603079662⟩, ⟨false, 3587256069140469⟩, ⟨false, 2587287905263276⟩, ⟨false, 1871927910139698⟩, ⟨false, 1358426353864671⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S14C0.highPanels =
      [some ⟨⟨7727, 16384⟩, ⟨5169, 8192⟩, [⟨false, 1493421731400493⟩, ⟨false, 991025144671548⟩, ⟨false, 658296177180994⟩, ⟨false, 437733132825866⟩, ⟨false, 291384830816270⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S14C0.highPanels =
      [some ⟨⟨5169, 8192⟩, ⟨6911, 8192⟩, [⟨false, 11664207721720939⟩, ⟨false, 10114400497170938⟩, ⟨false, 8812989335892963⟩, ⟨false, 7713707305411701⟩, ⟨false, 6779879280678730⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S14C0.highPanels =
      [some ⟨⟨6911, 8192⟩, ⟨1023, 1024⟩, [⟨false, 11058855209624816⟩, ⟨false, 10804653370430688⟩, ⟨false, 10559488644812313⟩, ⟨false, 10322986547610826⟩, ⟨false, 10094793510493018⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S14C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨153, 100⟩ ⟨309, 200⟩ ⟨167789, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S14C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨701, 17920⟩, [(⟨false, 283783266291278⟩, ⟨false, 42406621151708750⟩), (⟨false, 311321464261720⟩, ⟨false, 42337873552234539⟩), (⟨false, 338710044914005⟩, ⟨false, 42269323693138066⟩), (⟨false, 365949778893610⟩, ⟨false, 42200970895595892⟩), (⟨false, 393041432995744⟩, ⟨false, 42132814483322636⟩)]⟩,
      some ⟨⟨701, 17920⟩, ⟨601, 5120⟩, [(⟨false, 5558063130865983⟩, ⟨false, 68223442211048368⟩), (⟨false, 5959745036977126⟩, ⟨false, 66905728942570454⟩), (⟨false, 6338356599142074⟩, ⟨false, 65621380008787870⟩), (⟨false, 6694963946726681⟩, ⟨false, 64369401401502261⟩), (⟨false, 7030585778099026⟩, ⟨false, 63148840186349374⟩)]⟩,
      some ⟨⟨601, 5120⟩, ⟨7199, 35840⟩, [(⟨false, 13551633989758479⟩, ⟨false, 37385013303412872⟩), (⟨false, 13736054034738644⟩, ⟨false, 34660665737649510⟩), (⟨false, 13815383894656866⟩, ⟨false, 32152172268358192⟩), (⟨false, 13806117756655696⟩, ⟨false, 29841101631461915⟩), (⟨false, 13722589862949649⟩, ⟨false, 27710697116195535⟩)]⟩,
      some ⟨⟨7199, 35840⟩, ⟨963, 3584⟩, [(⟨false, 10799987859470731⟩, ⟨false, 11157847909654682⟩), (⟨false, 10052000052324429⟩, ⟨false, 9441177357436953⟩), (⟨false, 9285495642717334⟩, ⟨false, 7994796624672146⟩), (⟨false, 8524256327387195⟩, ⟨false, 6775157880365008⟩), (⟨false, 7784903417302794⟩, ⟨false, 5745887824392970⟩)]⟩,
      some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 3733841430411748⟩, ⟨false, 2121811973619623⟩), (⟨false, 3218868068139496⟩, ⟨false, 1645807645138433⟩), (⟨false, 2752752459077136⟩, ⟨false, 1276929022487797⟩), (⟨false, 2338435730946234⟩, ⟨false, 990990850256543⟩), (⟨false, 1975272288680777⟩, ⟨false, 769285236841514⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨7727, 16384⟩, [⟨false, 4989985603079662⟩, ⟨false, 3587256069140469⟩, ⟨false, 2587287905263276⟩, ⟨false, 1871927910139698⟩, ⟨false, 1358426353864671⟩]⟩,
      some ⟨⟨7727, 16384⟩, ⟨5169, 8192⟩, [⟨false, 1493421731400493⟩, ⟨false, 991025144671548⟩, ⟨false, 658296177180994⟩, ⟨false, 437733132825866⟩, ⟨false, 291384830816270⟩]⟩,
      some ⟨⟨5169, 8192⟩, ⟨6911, 8192⟩, [⟨false, 11664207721720939⟩, ⟨false, 10114400497170938⟩, ⟨false, 8812989335892963⟩, ⟨false, 7713707305411701⟩, ⟨false, 6779879280678730⟩]⟩,
      some ⟨⟨6911, 8192⟩, ⟨1023, 1024⟩, [⟨false, 11058855209624816⟩, ⟨false, 10804653370430688⟩, ⟨false, 10559488644812313⟩, ⟨false, 10322986547610826⟩, ⟨false, 10094793510493018⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S14C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨153, 100⟩ ⟨309, 200⟩ ⟨167789, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S14C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S14C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_low3)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_low4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN10To14S14C0.lowPanels = []))))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S14C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨309, 200⟩ prawitzN10To14S14C0.hHi prawitzN10To14S14C0.c ⟨⟨false, 53905366547996532⟩, ⟨false, 53905366547996534⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S14C0.highPanels = []))))))))))
    prawitzN10To14S14C0_fin

theorem prawitzN10To14Strip14_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip14 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip14_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip14 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip14_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S14C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S14C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S15C0_jsq :
    cellJsquareDI ⟨311, 200⟩ prawitzN10To14S15C0.zetaLo = some ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S15C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S15C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11219694703893448⟩, ⟨false, 132008882665196108⟩), (⟨false, 11877570727180890⟩, ⟨false, 129516466550176868⟩), (⟨false, 12474908726563232⟩, ⟨false, 127119437977101614⟩), (⟨false, 13016336657850482⟩, ⟨false, 124813196023290975⟩), (⟨false, 13506126330818682⟩, ⟨false, 122593404851738306⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S15C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S15C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 23198906914649186⟩, ⟨false, 31442821798927749⟩), (⟨false, 21981062328283989⟩, ⟨false, 27610177103029991⟩), (⟨false, 20713007926792797⟩, ⟨false, 24301886929463004⟩), (⟨false, 19435674497392618⟩, ⟨false, 21437926623577190⟩), (⟨false, 18177547313802441⟩, ⟨false, 18951669982222527⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S15C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S15C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1475, 2048⟩, [⟨false, 9446540692345901⟩, ⟨false, 6885057575092843⟩, ⟨false, 5043186590230769⟩, ⟨false, 3712019825761244⟩, ⟨false, 2745109909243819⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S15C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S15C0.highPanels =
      [some ⟨⟨1475, 2048⟩, ⟨1023, 1024⟩, [⟨false, 18978216784017431⟩, ⟨false, 17711805630672554⟩, ⟨false, 16582837143830081⟩, ⟨false, 15573190704505682⟩, ⟨false, 14666939700464602⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S15C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨309, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S15C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11219694703893448⟩, ⟨false, 132008882665196108⟩), (⟨false, 11877570727180890⟩, ⟨false, 129516466550176868⟩), (⟨false, 12474908726563232⟩, ⟨false, 127119437977101614⟩), (⟨false, 13016336657850482⟩, ⟨false, 124813196023290975⟩), (⟨false, 13506126330818682⟩, ⟨false, 122593404851738306⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 23198906914649186⟩, ⟨false, 31442821798927749⟩), (⟨false, 21981062328283989⟩, ⟨false, 27610177103029991⟩), (⟨false, 20713007926792797⟩, ⟨false, 24301886929463004⟩), (⟨false, 19435674497392618⟩, ⟨false, 21437926623577190⟩), (⟨false, 18177547313802441⟩, ⟨false, 18951669982222527⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1475, 2048⟩, [⟨false, 9446540692345901⟩, ⟨false, 6885057575092843⟩, ⟨false, 5043186590230769⟩, ⟨false, 3712019825761244⟩, ⟨false, 2745109909243819⟩]⟩,
      some ⟨⟨1475, 2048⟩, ⟨1023, 1024⟩, [⟨false, 18978216784017431⟩, ⟨false, 17711805630672554⟩, ⟨false, 16582837143830081⟩, ⟨false, 15573190704505682⟩, ⟨false, 14666939700464602⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S15C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨309, 200⟩ ⟨311, 200⟩ ⟨209087, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S15C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S15C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S15C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S15C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S15C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S15C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S15C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨311, 200⟩ prawitzN10To14S15C0.hHi prawitzN10To14S15C0.c ⟨⟨false, 55037494982635383⟩, ⟨false, 55037494982635384⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S15C0.highPanels = []))))))
    prawitzN10To14S15C0_fin

theorem prawitzN10To14Strip15_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip15 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip15_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip15 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip15_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S15C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S15C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S16C0_jsq :
    cellJsquareDI ⟨313, 200⟩ prawitzN10To14S16C0.zetaLo = some ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S16C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S16C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11351601913582916⟩, ⟨false, 132008503987586164⟩), (⟨false, 12017449026995294⟩, ⟨false, 129516049972579167⟩), (⟨false, 12622063272859748⟩, ⟨false, 127118983620646362⟩), (⟨false, 13170122899670379⟩, ⟨false, 124812704009025256⟩), (⟨false, 13665946129265035⟩, ⟨false, 122592875300626123⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S16C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S16C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 23592748071144406⟩, ⟨false, 31446369856265869⟩), (⟨false, 22360827064018054⟩, ⟨false, 27614086304795321⟩), (⟨false, 21076901740232557⟩, ⟨false, 24306106455590180⟩), (⟨false, 19782641940211124⟩, ⟨false, 21442403570655751⟩), (⟨false, 18507088979658355⟩, ⟨false, 18956351181925926⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S16C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S16C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨353, 512⟩, [⟨false, 8636686429225325⟩, ⟨false, 6231217824534385⟩, ⟨false, 4514554571211842⟩, ⟨false, 3284315682195293⟩, ⟨false, 2398992087105304⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S16C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S16C0.highPanels =
      [some ⟨⟨353, 512⟩, ⟨1023, 1024⟩, [⟨false, 20751916567936954⟩, ⟨false, 19268704197965382⟩, ⟨false, 17965217886268250⟩, ⟨false, 16815345045129791⟩, ⟨false, 15795893024822730⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S16C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨311, 200⟩ ⟨313, 200⟩ ⟨833763, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S16C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11351601913582916⟩, ⟨false, 132008503987586164⟩), (⟨false, 12017449026995294⟩, ⟨false, 129516049972579167⟩), (⟨false, 12622063272859748⟩, ⟨false, 127118983620646362⟩), (⟨false, 13170122899670379⟩, ⟨false, 124812704009025256⟩), (⟨false, 13665946129265035⟩, ⟨false, 122592875300626123⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 23592748071144406⟩, ⟨false, 31446369856265869⟩), (⟨false, 22360827064018054⟩, ⟨false, 27614086304795321⟩), (⟨false, 21076901740232557⟩, ⟨false, 24306106455590180⟩), (⟨false, 19782641940211124⟩, ⟨false, 21442403570655751⟩), (⟨false, 18507088979658355⟩, ⟨false, 18956351181925926⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨353, 512⟩, [⟨false, 8636686429225325⟩, ⟨false, 6231217824534385⟩, ⟨false, 4514554571211842⟩, ⟨false, 3284315682195293⟩, ⟨false, 2398992087105304⟩]⟩,
      some ⟨⟨353, 512⟩, ⟨1023, 1024⟩, [⟨false, 20751916567936954⟩, ⟨false, 19268704197965382⟩, ⟨false, 17965217886268250⟩, ⟨false, 16815345045129791⟩, ⟨false, 15795893024822730⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S16C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨311, 200⟩ ⟨313, 200⟩ ⟨833763, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S16C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S16C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S16C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S16C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S16C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S16C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S16C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨313, 200⟩ prawitzN10To14S16C0.hHi prawitzN10To14S16C0.c ⟨⟨false, 56174955711706997⟩, ⟨false, 56174955711706998⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S16C0.highPanels = []))))))
    prawitzN10To14S16C0_fin

theorem prawitzN10To14Strip16_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip16 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip16_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip16 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip16_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S16C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S16C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S17C0_jsq :
    cellJsquareDI ⟨63, 40⟩ prawitzN10To14S17C0.zetaLo = some ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S17C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S17C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1369, 7680⟩, [(⟨false, 15859577259042281⟩, ⟨false, 142220220058719151⟩), (⟨false, 16601134314339088⟩, ⟨false, 138902680324895216⟩), (⟨false, 17245652437804582⟩, ⟨false, 135747738464793544⟩), (⟨false, 17803066062279013⟩, ⟨false, 132745263386034999⟩), (⟨false, 18282399677739990⟩, ⟨false, 129886052334542209⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S17C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S17C0.lowPanels =
      [some ⟨⟨1369, 7680⟩, ⟨3, 10⟩, [(⟨false, 19508283744518833⟩, ⟨false, 21235148676831018⟩), (⟨false, 18214182087845507⟩, ⟨false, 18228015105723946⟩), (⟨false, 16902374343221220⟩, ⟨false, 15678018043710697⟩), (⟨false, 15609620075502886⟩, ⟨false, 13510648507439597⟩), (⟨false, 14360589594153126⟩, ⟨false, 11664339016253737⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S17C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S17C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨705, 1024⟩, [⟨false, 8925809867906525⟩, ⟨false, 6456245020837028⟩, ⟨false, 4688905900095952⟩, ⟨false, 3418996174310499⟩, ⟨false, 2502833589223445⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S17C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S17C0.highPanels =
      [some ⟨⟨705, 1024⟩, ⟨1023, 1024⟩, [⟨false, 21517018181731773⟩, ⟨false, 20025521586610278⟩, ⟨false, 18712438222546018⟩, ⟨false, 17552926323058301⟩, ⟨false, 16523897559576681⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S17C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨313, 200⟩ ⟨63, 40⟩ ⟨831189, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S17C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1369, 7680⟩, [(⟨false, 15859577259042281⟩, ⟨false, 142220220058719151⟩), (⟨false, 16601134314339088⟩, ⟨false, 138902680324895216⟩), (⟨false, 17245652437804582⟩, ⟨false, 135747738464793544⟩), (⟨false, 17803066062279013⟩, ⟨false, 132745263386034999⟩), (⟨false, 18282399677739990⟩, ⟨false, 129886052334542209⟩)]⟩,
      some ⟨⟨1369, 7680⟩, ⟨3, 10⟩, [(⟨false, 19508283744518833⟩, ⟨false, 21235148676831018⟩), (⟨false, 18214182087845507⟩, ⟨false, 18228015105723946⟩), (⟨false, 16902374343221220⟩, ⟨false, 15678018043710697⟩), (⟨false, 15609620075502886⟩, ⟨false, 13510648507439597⟩), (⟨false, 14360589594153126⟩, ⟨false, 11664339016253737⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨705, 1024⟩, [⟨false, 8925809867906525⟩, ⟨false, 6456245020837028⟩, ⟨false, 4688905900095952⟩, ⟨false, 3418996174310499⟩, ⟨false, 2502833589223445⟩]⟩,
      some ⟨⟨705, 1024⟩, ⟨1023, 1024⟩, [⟨false, 21517018181731773⟩, ⟨false, 20025521586610278⟩, ⟨false, 18712438222546018⟩, ⟨false, 17552926323058301⟩, ⟨false, 16523897559576681⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S17C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨313, 200⟩ ⟨63, 40⟩ ⟨831189, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S17C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S17C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S17C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S17C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S17C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S17C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S17C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨63, 40⟩ prawitzN10To14S17C0.hHi prawitzN10To14S17C0.c ⟨⟨false, 57317807934496048⟩, ⟨false, 57317807934496050⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S17C0.highPanels = []))))))
    prawitzN10To14S17C0_fin

theorem prawitzN10To14Strip17_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip17 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip17_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip17 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip17_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S17C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S17C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S18C0_jsq :
    cellJsquareDI ⟨317, 200⟩ prawitzN10To14S18C0.zetaLo = some ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S18C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S18C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11612951401564960⟩, ⟨false, 132008503987586164⟩), (⟨false, 12294551885686100⟩, ⟨false, 129516049972579167⟩), (⟨false, 12913536443417414⟩, ⟨false, 127118983620646362⟩), (⟨false, 13474683218336237⟩, ⟨false, 124812704009025256⟩), (⟨false, 13982402615570772⟩, ⟨false, 122592875300626123⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S18C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S18C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 24190753258927432⟩, ⟨false, 31446369856265869⟩), (⟨false, 22933858955180364⟩, ⟨false, 27614086304795321⟩), (⟨false, 21622475486027484⟩, ⟨false, 24306106455590180⟩), (⟨false, 20299432766305842⟩, ⟨false, 21442403570655751⟩), (⟨false, 18994635540796474⟩, ⟨false, 18956351181925926⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S18C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S18C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1471, 2048⟩, [⟨false, 10527727976786383⟩, ⟨false, 7745084962069196⟩, ⟨false, 5725521594972034⟩, ⟨false, 4252728258848172⟩, ⟨false, 3173518116063934⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S18C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S18C0.highPanels =
      [some ⟨⟨1471, 2048⟩, ⟨1023, 1024⟩, [⟨false, 20925070464453225⟩, ⟨false, 19648255281443634⟩, ⟨false, 18500990402450281⟩, ⟨false, 17468791431797925⟩, ⟨false, 16536665905082545⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S18C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨63, 40⟩ ⟨317, 200⟩ ⟨207157, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S18C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 11612951401564960⟩, ⟨false, 132008503987586164⟩), (⟨false, 12294551885686100⟩, ⟨false, 129516049972579167⟩), (⟨false, 12913536443417414⟩, ⟨false, 127118983620646362⟩), (⟨false, 13474683218336237⟩, ⟨false, 124812704009025256⟩), (⟨false, 13982402615570772⟩, ⟨false, 122592875300626123⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 24190753258927432⟩, ⟨false, 31446369856265869⟩), (⟨false, 22933858955180364⟩, ⟨false, 27614086304795321⟩), (⟨false, 21622475486027484⟩, ⟨false, 24306106455590180⟩), (⟨false, 20299432766305842⟩, ⟨false, 21442403570655751⟩), (⟨false, 18994635540796474⟩, ⟨false, 18956351181925926⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1471, 2048⟩, [⟨false, 10527727976786383⟩, ⟨false, 7745084962069196⟩, ⟨false, 5725521594972034⟩, ⟨false, 4252728258848172⟩, ⟨false, 3173518116063934⟩]⟩,
      some ⟨⟨1471, 2048⟩, ⟨1023, 1024⟩, [⟨false, 20925070464453225⟩, ⟨false, 19648255281443634⟩, ⟨false, 18500990402450281⟩, ⟨false, 17468791431797925⟩, ⟨false, 16536665905082545⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S18C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨63, 40⟩ ⟨317, 200⟩ ⟨207157, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S18C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S18C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S18C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S18C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S18C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S18C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S18C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨317, 200⟩ prawitzN10To14S18C0.hHi prawitzN10To14S18C0.c ⟨⟨false, 58465950942540497⟩, ⟨false, 58465950942540498⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S18C0.highPanels = []))))))
    prawitzN10To14S18C0_fin

theorem prawitzN10To14Strip18_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip18 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip18_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip18 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip18_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S18C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S18C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S19C0_jsq :
    cellJsquareDI ⟨319, 200⟩ prawitzN10To14S19C0.zetaLo = some ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S19C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S19C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2531, 12800⟩, [(⟨false, 19375081763210528⟩, ⟨false, 149839109598516372⟩), (⟨false, 20121445416528496⟩, ⟨false, 145924712728058845⟩), (⟨false, 20743894114456333⟩, ⟨false, 142230796105343058⟩), (⟨false, 21257664492733554⟩, ⟨false, 138741542907365171⟩), (⟨false, 21676183898876806⟩, ⟨false, 135442848875921072⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S19C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S19C0.lowPanels =
      [some ⟨⟨2531, 12800⟩, ⟨3, 10⟩, [(⟨false, 16452316038479094⟩, ⟨false, 15790466789406705⟩), (⟨false, 15240906797702406⟩, ⟨false, 13360857568279361⟩), (⟨false, 14024536343012202⟩, ⟨false, 11322762083679155⟩), (⟨false, 12835966315279576⟩, ⟨false, 9610136219396038⟩), (⟨false, 11696873386175698⟩, ⟨false, 8168568039416096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S19C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S19C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1475, 2048⟩, [⟨false, 10957210755152898⟩, ⟨false, 8079074964333300⟩, ⟨false, 5983692191167766⟩, ⟨false, 4451276444117827⟩, ⟨false, 3325531819186366⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S19C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S19C0.highPanels =
      [some ⟨⟨1475, 2048⟩, ⟨1023, 1024⟩, [⟨false, 19395880740607958⟩, ⟨false, 18122383143563589⟩, ⟨false, 16984025019551388⟩, ⟨false, 15964448938926051⟩, ⟨false, 15047725827091029⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S19C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨317, 200⟩ ⟨319, 200⟩ ⟨413039, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S19C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2531, 12800⟩, [(⟨false, 19375081763210528⟩, ⟨false, 149839109598516372⟩), (⟨false, 20121445416528496⟩, ⟨false, 145924712728058845⟩), (⟨false, 20743894114456333⟩, ⟨false, 142230796105343058⟩), (⟨false, 21257664492733554⟩, ⟨false, 138741542907365171⟩), (⟨false, 21676183898876806⟩, ⟨false, 135442848875921072⟩)]⟩,
      some ⟨⟨2531, 12800⟩, ⟨3, 10⟩, [(⟨false, 16452316038479094⟩, ⟨false, 15790466789406705⟩), (⟨false, 15240906797702406⟩, ⟨false, 13360857568279361⟩), (⟨false, 14024536343012202⟩, ⟨false, 11322762083679155⟩), (⟨false, 12835966315279576⟩, ⟨false, 9610136219396038⟩), (⟨false, 11696873386175698⟩, ⟨false, 8168568039416096⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1475, 2048⟩, [⟨false, 10957210755152898⟩, ⟨false, 8079074964333300⟩, ⟨false, 5983692191167766⟩, ⟨false, 4451276444117827⟩, ⟨false, 3325531819186366⟩]⟩,
      some ⟨⟨1475, 2048⟩, ⟨1023, 1024⟩, [⟨false, 19395880740607958⟩, ⟨false, 18122383143563589⟩, ⟨false, 16984025019551388⟩, ⟨false, 15964448938926051⟩, ⟨false, 15047725827091029⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S19C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨317, 200⟩ ⟨319, 200⟩ ⟨413039, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S19C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S19C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S19C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S19C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S19C0.lowPanels = []))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S19C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S19C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨319, 200⟩ prawitzN10To14S19C0.hHi prawitzN10To14S19C0.c ⟨⟨false, 59619496955903352⟩, ⟨false, 59619496955903353⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN10To14S19C0.highPanels = []))))))
    prawitzN10To14S19C0_fin

theorem prawitzN10To14Strip19_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip19 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip19_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip19 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip19_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S19C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S19C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S20C0_jsq :
    cellJsquareDI ⟨323, 200⟩ prawitzN10To14S20C0.zetaLo = some ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S20C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨701, 17920⟩, [(⟨false, 279250773080867⟩, ⟨false, 42449678258203565⟩), (⟨false, 306401703388148⟩, ⟨false, 42385104329399455⟩), (⟨false, 333414585337867⟩, ⟨false, 42320704613051349⟩), (⟨false, 360290085070824⟩, ⟨false, 42256478548289993⟩), (⟨false, 387028865609424⟩, ⟨false, 42192425576212660⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S20C0.lowPanels =
      [some ⟨⟨701, 17920⟩, ⟨2197, 17920⟩, [(⟨false, 6225755547953764⟩, ⟨false, 72541341119050237⟩), (⟨false, 6673344269060831⟩, ⟨false, 71139098503434749⟩), (⟨false, 7094838421385761⟩, ⟨false, 69772918052327016⟩), (⟨false, 7491465729936152⟩, ⟨false, 68441709106115240⟩), (⟨false, 7864398527317771⟩, ⟨false, 67144407664127341⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S20C0.lowPanels =
      [some ⟨⟨2197, 17920⟩, ⟨3693, 17920⟩, [(⟨false, 14283847024074682⟩, ⟨false, 37162246110069686⟩), (⟨false, 14487644889021370⟩, ⟨false, 34444930690119035⟩), (⟨false, 14580188403828098⟩, ⟨false, 31942531845230427⟩), (⟨false, 14578684255927101⟩, ⟨false, 29636806286771648⟩), (⟨false, 14498121515115918⟩, ⟨false, 27511153803061982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S20C0.lowPanels =
      [some ⟨⟨3693, 17920⟩, ⟨19821, 71680⟩, [(⟨false, 11909402775501495⟩, ⟨false, 11713066573512318⟩), (⟨false, 11118932968393356⟩, ⟨false, 9927899156460847⟩), (⟨false, 10302734764859818⟩, ⟨false, 8421314127581908⟩), (⟨false, 9487103614427875⟩, ⟨false, 7148802777197835⟩), (⟨false, 8690665813682444⟩, ⟨false, 6073131355984359⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_low4 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S20C0.lowPanels =
      [some ⟨⟨19821, 71680⟩, ⟨3, 10⟩, [(⟨false, 3103363417632607⟩, ⟨false, 1730987625721031⟩), (⟨false, 2705250120974171⟩, ⟨false, 1353505341989043⟩), (⟨false, 2339123826502226⟩, ⟨false, 1058485109880372⟩), (⟨false, 2008850204527691⟩, ⟨false, 827881593838960⟩), (⟨false, 1715297116468716⟩, ⟨false, 647605179926668⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S20C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨7761, 16384⟩, [⟨false, 6727790672810890⟩, ⟨false, 4960539805022026⟩, ⟨false, 3667584648508611⟩, ⟨false, 2718867029194572⟩, ⟨false, 2020747823438419⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S20C0.highPanels =
      [some ⟨⟨7761, 16384⟩, ⟨2631, 4096⟩, [⟨false, 2241565048773258⟩, ⟨false, 1543105238468060⟩, ⟨false, 1063296777727408⟩, ⟨false, 733400676542154⟩, ⟨false, 506371528481624⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S20C0.highPanels =
      [some ⟨⟨2631, 4096⟩, ⟨873, 1024⟩, [⟨false, 12932916734304144⟩, ⟨false, 11328555797421421⟩, ⟨false, 9964876547916983⟩, ⟨false, 8800079335232167⟩, ⟨false, 7800403235541430⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S20C0.highPanels =
      [some ⟨⟨873, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10044700104600251⟩, ⟨false, 9831497648274870⟩, ⟨false, 9625059527657510⟩, ⟨false, 9425139008412616⟩, ⟨false, 9231499179783557⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S20C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨319, 200⟩ ⟨323, 200⟩ ⟨821013, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S20C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨701, 17920⟩, [(⟨false, 279250773080867⟩, ⟨false, 42449678258203565⟩), (⟨false, 306401703388148⟩, ⟨false, 42385104329399455⟩), (⟨false, 333414585337867⟩, ⟨false, 42320704613051349⟩), (⟨false, 360290085070824⟩, ⟨false, 42256478548289993⟩), (⟨false, 387028865609424⟩, ⟨false, 42192425576212660⟩)]⟩,
      some ⟨⟨701, 17920⟩, ⟨2197, 17920⟩, [(⟨false, 6225755547953764⟩, ⟨false, 72541341119050237⟩), (⟨false, 6673344269060831⟩, ⟨false, 71139098503434749⟩), (⟨false, 7094838421385761⟩, ⟨false, 69772918052327016⟩), (⟨false, 7491465729936152⟩, ⟨false, 68441709106115240⟩), (⟨false, 7864398527317771⟩, ⟨false, 67144407664127341⟩)]⟩,
      some ⟨⟨2197, 17920⟩, ⟨3693, 17920⟩, [(⟨false, 14283847024074682⟩, ⟨false, 37162246110069686⟩), (⟨false, 14487644889021370⟩, ⟨false, 34444930690119035⟩), (⟨false, 14580188403828098⟩, ⟨false, 31942531845230427⟩), (⟨false, 14578684255927101⟩, ⟨false, 29636806286771648⟩), (⟨false, 14498121515115918⟩, ⟨false, 27511153803061982⟩)]⟩,
      some ⟨⟨3693, 17920⟩, ⟨19821, 71680⟩, [(⟨false, 11909402775501495⟩, ⟨false, 11713066573512318⟩), (⟨false, 11118932968393356⟩, ⟨false, 9927899156460847⟩), (⟨false, 10302734764859818⟩, ⟨false, 8421314127581908⟩), (⟨false, 9487103614427875⟩, ⟨false, 7148802777197835⟩), (⟨false, 8690665813682444⟩, ⟨false, 6073131355984359⟩)]⟩,
      some ⟨⟨19821, 71680⟩, ⟨3, 10⟩, [(⟨false, 3103363417632607⟩, ⟨false, 1730987625721031⟩), (⟨false, 2705250120974171⟩, ⟨false, 1353505341989043⟩), (⟨false, 2339123826502226⟩, ⟨false, 1058485109880372⟩), (⟨false, 2008850204527691⟩, ⟨false, 827881593838960⟩), (⟨false, 1715297116468716⟩, ⟨false, 647605179926668⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨7761, 16384⟩, [⟨false, 6727790672810890⟩, ⟨false, 4960539805022026⟩, ⟨false, 3667584648508611⟩, ⟨false, 2718867029194572⟩, ⟨false, 2020747823438419⟩]⟩,
      some ⟨⟨7761, 16384⟩, ⟨2631, 4096⟩, [⟨false, 2241565048773258⟩, ⟨false, 1543105238468060⟩, ⟨false, 1063296777727408⟩, ⟨false, 733400676542154⟩, ⟨false, 506371528481624⟩]⟩,
      some ⟨⟨2631, 4096⟩, ⟨873, 1024⟩, [⟨false, 12932916734304144⟩, ⟨false, 11328555797421421⟩, ⟨false, 9964876547916983⟩, ⟨false, 8800079335232167⟩, ⟨false, 7800403235541430⟩]⟩,
      some ⟨⟨873, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10044700104600251⟩, ⟨false, 9831497648274870⟩, ⟨false, 9625059527657510⟩, ⟨false, 9425139008412616⟩, ⟨false, 9231499179783557⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S20C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨319, 200⟩ ⟨323, 200⟩ ⟨821013, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S20C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S20C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_low3)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 4 prawitzN10To14S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_low4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN10To14S20C0.lowPanels = []))))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S20C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨323, 200⟩ prawitzN10To14S20C0.hHi prawitzN10To14S20C0.c ⟨⟨false, 61942714361366906⟩, ⟨false, 61942714361366907⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S20C0.highPanels = []))))))))))
    prawitzN10To14S20C0_fin

theorem prawitzN10To14Strip20_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip20 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip20_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip20 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip20_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S20C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S20C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S21C0_jsq :
    cellJsquareDI ⟨327, 200⟩ prawitzN10To14S21C0.zetaLo = some ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S21C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 961472138761486⟩, ⟨false, 63721279296521609⟩), (⟨false, 1051227857502926⟩, ⟨false, 63500613873236043⟩), (⟨false, 1139873315629696⟩, ⟨false, 63281329896078200⟩), (⟨false, 1227421013419294⟩, ⟨false, 63063417013908502⟩), (⟨false, 1313883314783333⟩, ⟨false, 62846864960122632⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S21C0.lowPanels =
      [some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 8830744630250922⟩, ⟨false, 63719123728418057⟩), (⟨false, 9367424277609380⟩, ⟨false, 61836099079963063⟩), (⟨false, 9856483949480712⟩, ⟨false, 60020776681110316⟩), (⟨false, 10301028258564092⟩, ⟨false, 58270368591024109⟩), (⟨false, 10703972392308359⟩, ⟨false, 56582202821062310⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S21C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 20863291483495564⟩, ⟨false, 34495870962099727⟩), (⟨false, 20411937390026742⟩, ⟨false, 30999871971255468⟩), (⟨false, 19831753007031071⟩, ⟨false, 27893820170820001⟩), (⟨false, 19159554463319675⟩, ⟨false, 25130215186672705⟩), (⟨false, 18424667253132551⟩, ⟨false, 22667786837637700⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_low3 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S21C0.lowPanels =
      [some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 6021785641115515⟩, ⟨false, 3663337266971062⟩), (⟨false, 5331012509967570⟩, ⟨false, 2916496544630793⟩), (⟨false, 4682236419972046⟩, ⟨false, 2322807907776371⟩), (⟨false, 4085386327530695⟩, ⟨false, 1850679951555950⟩), (⟨false, 3544845590515349⟩, ⟨false, 1475076015635937⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S21C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨41943, 81920⟩, [⟨false, 7564026125383082⟩, ⟨false, 5560160415321693⟩, ⟨false, 4099022688297148⟩, ⟨false, 3030425230427132⟩, ⟨false, 2246594585387867⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S21C0.highPanels =
      [some ⟨⟨41943, 81920⟩, ⟨3007, 4096⟩, [⟨false, 5570517723515989⟩, ⟨false, 4272556610878119⟩, ⟨false, 3293932888119837⟩, ⟨false, 2552090290870524⟩, ⟨false, 1986740034180501⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S21C0.highPanels =
      [some ⟨⟨3007, 4096⟩, ⟨125, 128⟩, [⟨false, 20604782647598830⟩, ⟨false, 19465889905246956⟩, ⟨false, 18428104574976391⟩, ⟨false, 17480677215738992⟩, ⟨false, 16614114830489352⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_high3 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S21C0.highPanels =
      [some ⟨⟨125, 128⟩, ⟨1023, 1024⟩, [⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S21C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨323, 200⟩ ⟨327, 200⟩ ⟨163199, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S21C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 961472138761486⟩, ⟨false, 63721279296521609⟩), (⟨false, 1051227857502926⟩, ⟨false, 63500613873236043⟩), (⟨false, 1139873315629696⟩, ⟨false, 63281329896078200⟩), (⟨false, 1227421013419294⟩, ⟨false, 63063417013908502⟩), (⟨false, 1313883314783333⟩, ⟨false, 62846864960122632⟩)]⟩,
      some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 8830744630250922⟩, ⟨false, 63719123728418057⟩), (⟨false, 9367424277609380⟩, ⟨false, 61836099079963063⟩), (⟨false, 9856483949480712⟩, ⟨false, 60020776681110316⟩), (⟨false, 10301028258564092⟩, ⟨false, 58270368591024109⟩), (⟨false, 10703972392308359⟩, ⟨false, 56582202821062310⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 20863291483495564⟩, ⟨false, 34495870962099727⟩), (⟨false, 20411937390026742⟩, ⟨false, 30999871971255468⟩), (⟨false, 19831753007031071⟩, ⟨false, 27893820170820001⟩), (⟨false, 19159554463319675⟩, ⟨false, 25130215186672705⟩), (⟨false, 18424667253132551⟩, ⟨false, 22667786837637700⟩)]⟩,
      some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 6021785641115515⟩, ⟨false, 3663337266971062⟩), (⟨false, 5331012509967570⟩, ⟨false, 2916496544630793⟩), (⟨false, 4682236419972046⟩, ⟨false, 2322807907776371⟩), (⟨false, 4085386327530695⟩, ⟨false, 1850679951555950⟩), (⟨false, 3544845590515349⟩, ⟨false, 1475076015635937⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨41943, 81920⟩, [⟨false, 7564026125383082⟩, ⟨false, 5560160415321693⟩, ⟨false, 4099022688297148⟩, ⟨false, 3030425230427132⟩, ⟨false, 2246594585387867⟩]⟩,
      some ⟨⟨41943, 81920⟩, ⟨3007, 4096⟩, [⟨false, 5570517723515989⟩, ⟨false, 4272556610878119⟩, ⟨false, 3293932888119837⟩, ⟨false, 2552090290870524⟩, ⟨false, 1986740034180501⟩]⟩,
      some ⟨⟨3007, 4096⟩, ⟨125, 128⟩, [⟨false, 20604782647598830⟩, ⟨false, 19465889905246956⟩, ⟨false, 18428104574976391⟩, ⟨false, 17480677215738992⟩, ⟨false, 16614114830489352⟩]⟩,
      some ⟨⟨125, 128⟩, ⟨1023, 1024⟩, [⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩, ⟨false, 316177657993053⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S21C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨323, 200⟩ ⟨327, 200⟩ ⟨163199, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S21C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S21C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_low2)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S21C0.lowPanels = []))))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_high2)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val 3 prawitzN10To14S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S21C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨327, 200⟩ prawitzN10To14S21C0.hHi prawitzN10To14S21C0.c ⟨⟨false, 64287452655327676⟩, ⟨false, 64287452655327677⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN10To14S21C0.highPanels = []))))))))))
    prawitzN10To14S21C0_fin

theorem prawitzN10To14Strip21_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip21 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip21_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip21 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip21_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S21C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S21C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN10To14S22C0_jsq :
    cellJsquareDI ⟨331, 200⟩ prawitzN10To14S22C0.zetaLo = some ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_low0 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S22C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2169983772175151⟩, ⟨false, 83227401563415217⟩), (⟨false, 2361821556245792⟩, ⟨false, 82737441375650071⟩), (⟨false, 2549440039281807⟩, ⟨false, 82252805544140203⟩), (⟨false, 2732922607464313⟩, ⟨false, 81773424412716073⟩), (⟨false, 2912351057312754⟩, ⟨false, 81299229321638991⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_low1 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S22C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 26763865957717030⟩, ⟨false, 79158210519725795⟩), (⟨false, 26960012510201717⟩, ⟨false, 74316674590515671⟩), (⟨false, 26980014965144580⟩, ⟨false, 69875854214318220⟩), (⟨false, 26858770751617808⟩, ⟨false, 65795137602019871⟩), (⟨false, 26625218997859274⟩, ⟨false, 62038298752220089⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_low2 :
    evalLowChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S22C0.lowPanels =
      [some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8061252907831057⟩, ⟨false, 5429767049248409⟩), (⟨false, 7246630211246488⟩, ⟨false, 4398743670701864⟩), (⟨false, 6463766872887675⟩, ⟨false, 3565403357583640⟩), (⟨false, 5728328948925151⟩, ⟨false, 2891473568990735⟩), (⟨false, 5049063362476086⟩, ⟨false, 2346163104747594⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_high0 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S22C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨24843, 40960⟩, [⟨false, 9791129873931681⟩, ⟨false, 7208234359107051⟩, ⟨false, 5323902211049450⟩, ⟨false, 3944853665391369⟩, ⟨false, 2932378018989234⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_high1 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S22C0.highPanels =
      [some ⟨⟨24843, 40960⟩, ⟨7717, 8192⟩, [⟨false, 22346034750389581⟩, ⟨false, 20303833765354326⟩, ⟨false, 18561932398594958⟩, ⟨false, 17065576511296497⟩, ⟨false, 15770961491922925⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_high2 :
    evalHighChunk16 [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S22C0.highPanels =
      [some ⟨⟨7717, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1906896672948299⟩, ⟨false, 1903696565028675⟩, ⟨false, 1900508792666449⟩, ⟨false, 1897333308311358⟩, ⟨false, 1894170064596431⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN10To14S22C0_fin :
    checkHCellHeaderAndFinish [10, 11, 12, 13, 14] ⟨327, 200⟩ ⟨331, 200⟩ ⟨405511, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S22C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2169983772175151⟩, ⟨false, 83227401563415217⟩), (⟨false, 2361821556245792⟩, ⟨false, 82737441375650071⟩), (⟨false, 2549440039281807⟩, ⟨false, 82252805544140203⟩), (⟨false, 2732922607464313⟩, ⟨false, 81773424412716073⟩), (⟨false, 2912351057312754⟩, ⟨false, 81299229321638991⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨4441, 17920⟩, [(⟨false, 26763865957717030⟩, ⟨false, 79158210519725795⟩), (⟨false, 26960012510201717⟩, ⟨false, 74316674590515671⟩), (⟨false, 26980014965144580⟩, ⟨false, 69875854214318220⟩), (⟨false, 26858770751617808⟩, ⟨false, 65795137602019871⟩), (⟨false, 26625218997859274⟩, ⟨false, 62038298752220089⟩)]⟩,
      some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 8061252907831057⟩, ⟨false, 5429767049248409⟩), (⟨false, 7246630211246488⟩, ⟨false, 4398743670701864⟩), (⟨false, 6463766872887675⟩, ⟨false, 3565403357583640⟩), (⟨false, 5728328948925151⟩, ⟨false, 2891473568990735⟩), (⟨false, 5049063362476086⟩, ⟨false, 2346163104747594⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨24843, 40960⟩, [⟨false, 9791129873931681⟩, ⟨false, 7208234359107051⟩, ⟨false, 5323902211049450⟩, ⟨false, 3944853665391369⟩, ⟨false, 2932378018989234⟩]⟩,
      some ⟨⟨24843, 40960⟩, ⟨7717, 8192⟩, [⟨false, 22346034750389581⟩, ⟨false, 20303833765354326⟩, ⟨false, 18561932398594958⟩, ⟨false, 17065576511296497⟩, ⟨false, 15770961491922925⟩]⟩,
      some ⟨⟨7717, 8192⟩, ⟨1023, 1024⟩, [⟨false, 1906896672948299⟩, ⟨false, 1903696565028675⟩, ⟨false, 1900508792666449⟩, ⟨false, 1897333308311358⟩, ⟨false, 1894170064596431⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14S22C0_ok :
    checkHCellSpec [10, 11, 12, 13, 14] ⟨327, 200⟩ ⟨331, 200⟩ ⟨405511, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN10To14S22C0 = true :=
  checkHCellSpec_of_chunks prawitzN10To14S22C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_low0)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_low1)
        ((evalLowChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S22C0.lowPanels = []))))))))
    ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 0 prawitzN10To14S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_high0)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 1 prawitzN10To14S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_high1)
        ((evalHighChunks_step [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val 2 prawitzN10To14S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN10To14S22C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [10, 11, 12, 13, 14] ⟨331, 200⟩ prawitzN10To14S22C0.hHi prawitzN10To14S22C0.c ⟨⟨false, 66653861050424017⟩, ⟨false, 66653861050424018⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN10To14S22C0.highPanels = []))))))))
    prawitzN10To14S22C0_fin

theorem prawitzN10To14Strip22_header_ok :
    checkRhoStripHeader [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip22 = true := by
  prawitz_kernel_rfl

theorem prawitzN10To14Strip22_ok :
    checkRhoStripSpec [10, 11, 12, 13, 14] prawitzDefaultEps prawitzFourierTarget prawitzN10To14Strip22 = true := by
  refine checkRhoStripSpec_of_cells prawitzN10To14Strip22_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN10To14S22C0] at hcell
  cases hcell with
  | head => exact prawitzN10To14S22C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
