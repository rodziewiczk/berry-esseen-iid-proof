module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN15To19

/-!
# Kernel Verification Slice `PrawitzN15To19Checks02` for n = 15..19 on [33/25, 19/10]

Verifies strips `prawitzN15To19Strip17` through `prawitzN15To19Strip28` (`12` cells,
`593` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN15To19S17C0_jsq :
    cellJsquareDI ⟨189, 125⟩ prawitzN15To19S17C0.zetaLo = some ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S17C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S17C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 13236466578361753⟩, ⟨false, 120456137526121277⟩), (⟨false, 13613471161772409⟩, ⟨false, 118397469030082666⟩), (⟨false, 13951979845596587⟩, ⟨false, 116413697650341885⟩), (⟨false, 14255025124140313⟩, ⟨false, 114501361453087280⟩), (⟨false, 14525388659509730⟩, ⟨false, 112657271815690365⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S17C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S17C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 16467628279144269⟩, ⟨false, 16813329772959046⟩), (⟨false, 15356486948211743⟩, ⟨false, 14926255225771176⟩), (⟨false, 14300807805726197⟩, ⟨false, 13275305122901611⟩), (⟨false, 13304347881603097⟩, ⟨false, 11827477819655104⟩), (⟨false, 12368452425460996⟩, ⟨false, 10554878615923360⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S17C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S17C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨6909, 8192⟩, [⟨false, 5262301123569228⟩, ⟨false, 4379143499650958⟩, ⟨false, 3673650554816512⟩, ⟨false, 3104348618646927⟩, ⟨false, 2640584122219258⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S17C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S17C0.highPanels =
      [some ⟨⟨6909, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7986991402105363⟩, ⟨false, 7720484389020761⟩, ⟨false, 7466995169968898⟩, ⟨false, 7225778418872369⟩, ⟨false, 6996134899627969⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S17C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨373, 250⟩ ⟨189, 125⟩ ⟨2119, 2500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S17C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 13236466578361753⟩, ⟨false, 120456137526121277⟩), (⟨false, 13613471161772409⟩, ⟨false, 118397469030082666⟩), (⟨false, 13951979845596587⟩, ⟨false, 116413697650341885⟩), (⟨false, 14255025124140313⟩, ⟨false, 114501361453087280⟩), (⟨false, 14525388659509730⟩, ⟨false, 112657271815690365⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 16467628279144269⟩, ⟨false, 16813329772959046⟩), (⟨false, 15356486948211743⟩, ⟨false, 14926255225771176⟩), (⟨false, 14300807805726197⟩, ⟨false, 13275305122901611⟩), (⟨false, 13304347881603097⟩, ⟨false, 11827477819655104⟩), (⟨false, 12368452425460996⟩, ⟨false, 10554878615923360⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨6909, 8192⟩, [⟨false, 5262301123569228⟩, ⟨false, 4379143499650958⟩, ⟨false, 3673650554816512⟩, ⟨false, 3104348618646927⟩, ⟨false, 2640584122219258⟩]⟩,
      some ⟨⟨6909, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7986991402105363⟩, ⟨false, 7720484389020761⟩, ⟨false, 7466995169968898⟩, ⟨false, 7225778418872369⟩, ⟨false, 6996134899627969⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S17C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨373, 250⟩ ⟨189, 125⟩ ⟨2119, 2500⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S17C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S17C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S17C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S17C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S17C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S17C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S17C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨189, 125⟩ prawitzN15To19S17C0.hHi prawitzN15To19S17C0.c ⟨⟨false, 50207113112788834⟩, ⟨false, 50207113112788835⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S17C0.highPanels = []))))))
    prawitzN15To19S17C0_fin

theorem prawitzN15To19Strip17_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip17 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip17_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip17 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip17_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S17C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S17C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S18C0_jsq :
    cellJsquareDI ⟨383, 250⟩ prawitzN15To19S18C0.zetaLo = some ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S18C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S18C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨195, 1024⟩, [(⟨false, 19837149091998474⟩, ⟨false, 129608401117116275⟩), (⟨false, 20106604869567302⟩, ⟨false, 126768821505750577⟩), (⟨false, 20318540312704410⟩, ⟨false, 124071955729906259⟩), (⟨false, 20480129310618413⟩, ⟨false, 121508377444784209⟩), (⟨false, 20597762902909650⟩, ⟨false, 119069602246375928⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S18C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S18C0.lowPanels =
      [some ⟨⟨195, 1024⟩, ⟨3, 10⟩, [(⟨false, 10825827471636122⟩, ⟨false, 7669896186745668⟩), (⟨false, 9821792749224240⟩, ⟨false, 6563379513771927⟩), (⟨false, 8892863023799774⟩, ⟨false, 5625126239279486⟩), (⟨false, 8038802070661649⟩, ⟨false, 4828123514322522⟩), (⟨false, 7257473295724878⟩, ⟨false, 4149931101663662⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S18C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S18C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 4453235284694459⟩, ⟨false, 3641797008246026⟩, ⟨false, 3002651666215260⟩, ⟨false, 2494318664128547⟩, ⟨false, 2086282345509882⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S18C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S18C0.highPanels =
      [some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 10263979312093401⟩, ⟨false, 9877932775387048⟩, ⟨false, 9515136309839722⟩, ⟨false, 9175548737505482⟩, ⟨false, 8858008477665638⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S18C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨189, 125⟩ ⟨383, 250⟩ ⟨842339, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S18C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨195, 1024⟩, [(⟨false, 19837149091998474⟩, ⟨false, 129608401117116275⟩), (⟨false, 20106604869567302⟩, ⟨false, 126768821505750577⟩), (⟨false, 20318540312704410⟩, ⟨false, 124071955729906259⟩), (⟨false, 20480129310618413⟩, ⟨false, 121508377444784209⟩), (⟨false, 20597762902909650⟩, ⟨false, 119069602246375928⟩)]⟩,
      some ⟨⟨195, 1024⟩, ⟨3, 10⟩, [(⟨false, 10825827471636122⟩, ⟨false, 7669896186745668⟩), (⟨false, 9821792749224240⟩, ⟨false, 6563379513771927⟩), (⟨false, 8892863023799774⟩, ⟨false, 5625126239279486⟩), (⟨false, 8038802070661649⟩, ⟨false, 4828123514322522⟩), (⟨false, 7257473295724878⟩, ⟨false, 4149931101663662⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 4453235284694459⟩, ⟨false, 3641797008246026⟩, ⟨false, 3002651666215260⟩, ⟨false, 2494318664128547⟩, ⟨false, 2086282345509882⟩]⟩,
      some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 10263979312093401⟩, ⟨false, 9877932775387048⟩, ⟨false, 9515136309839722⟩, ⟨false, 9175548737505482⟩, ⟨false, 8858008477665638⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S18C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨189, 125⟩ ⟨383, 250⟩ ⟨842339, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S18C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S18C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S18C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S18C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S18C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S18C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S18C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨383, 250⟩ prawitzN15To19S18C0.hHi prawitzN15To19S18C0.c ⟨⟨false, 52441563670125988⟩, ⟨false, 52441563670125989⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S18C0.highPanels = []))))))
    prawitzN15To19S18C0_fin

theorem prawitzN15To19Strip18_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip18 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip18_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip18 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip18_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S18C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S18C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S19C0_jsq :
    cellJsquareDI ⟨393, 250⟩ prawitzN15To19S19C0.zetaLo = some ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S19C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2955624220789286⟩, ⟨false, 80595579346200050⟩), (⟨false, 3118735864702001⟩, ⟨false, 80118650912259176⟩), (⟨false, 3278086335909766⟩, ⟨false, 79647011803884850⟩), (⟨false, 3433752929894220⟩, ⟨false, 79180591008270171⟩), (⟨false, 3585811413492961⟩, ⟨false, 78719318557752903⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S19C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨581, 2560⟩, [(⟨false, 21846101710138467⟩, ⟨false, 55378959390644383⟩), (⟨false, 21644837544438572⟩, ⟨false, 52439109822515223⟩), (⟨false, 21388338357659647⟩, ⟨false, 49704207567824766⟩), (⟨false, 21087722557936460⟩, ⟨false, 47156692508936273⟩), (⟨false, 20752366946086172⟩, ⟨false, 44780730349380178⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S19C0.lowPanels =
      [some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 6104578426112906⟩, ⟨false, 3263618310410330⟩), (⟨false, 5386343066897307⟩, ⟨false, 2694655931403011⟩), (⟨false, 4738319427245464⟩, ⟨false, 2226862528410158⟩), (⟨false, 4157536352512518⟩, ⟨false, 1841880017906683⟩), (⟨false, 3635891600807161⟩, ⟨false, 1524750230150879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S19C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨163, 256⟩, [⟨false, 1610147828875600⟩, ⟨false, 1187272132332328⟩, ⟨false, 879153574293029⟩, ⟨false, 653684107184460⟩, ⟨false, 487995313522865⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S19C0.highPanels =
      [some ⟨⟨163, 256⟩, ⟨3837, 4096⟩, [⟨false, 11155483208352126⟩, ⟨false, 10314051503154146⟩, ⟨false, 9571942390731653⟩, ⟨false, 8913786718965196⟩, ⟨false, 8326749959299596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S19C0.highPanels =
      [some ⟨⟨3837, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2113838654282199⟩, ⟨false, 2101775536129826⟩, ⟨false, 2089807240955916⟩, ⟨false, 2077932948427365⟩, ⟨false, 2066151845613518⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S19C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨383, 250⟩ ⟨393, 250⟩ ⟨20799, 25000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S19C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2955624220789286⟩, ⟨false, 80595579346200050⟩), (⟨false, 3118735864702001⟩, ⟨false, 80118650912259176⟩), (⟨false, 3278086335909766⟩, ⟨false, 79647011803884850⟩), (⟨false, 3433752929894220⟩, ⟨false, 79180591008270171⟩), (⟨false, 3585811413492961⟩, ⟨false, 78719318557752903⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨581, 2560⟩, [(⟨false, 21846101710138467⟩, ⟨false, 55378959390644383⟩), (⟨false, 21644837544438572⟩, ⟨false, 52439109822515223⟩), (⟨false, 21388338357659647⟩, ⟨false, 49704207567824766⟩), (⟨false, 21087722557936460⟩, ⟨false, 47156692508936273⟩), (⟨false, 20752366946086172⟩, ⟨false, 44780730349380178⟩)]⟩,
      some ⟨⟨581, 2560⟩, ⟨3, 10⟩, [(⟨false, 6104578426112906⟩, ⟨false, 3263618310410330⟩), (⟨false, 5386343066897307⟩, ⟨false, 2694655931403011⟩), (⟨false, 4738319427245464⟩, ⟨false, 2226862528410158⟩), (⟨false, 4157536352512518⟩, ⟨false, 1841880017906683⟩), (⟨false, 3635891600807161⟩, ⟨false, 1524750230150879⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨163, 256⟩, [⟨false, 1610147828875600⟩, ⟨false, 1187272132332328⟩, ⟨false, 879153574293029⟩, ⟨false, 653684107184460⟩, ⟨false, 487995313522865⟩]⟩,
      some ⟨⟨163, 256⟩, ⟨3837, 4096⟩, [⟨false, 11155483208352126⟩, ⟨false, 10314051503154146⟩, ⟨false, 9571942390731653⟩, ⟨false, 8913786718965196⟩, ⟨false, 8326749959299596⟩]⟩,
      some ⟨⟨3837, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2113838654282199⟩, ⟨false, 2101775536129826⟩, ⟨false, 2089807240955916⟩, ⟨false, 2077932948427365⟩, ⟨false, 2066151845613518⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S19C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨383, 250⟩ ⟨393, 250⟩ ⟨20799, 25000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S19C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S19C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S19C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S19C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S19C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S19C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨393, 250⟩ prawitzN15To19S19C0.hHi prawitzN15To19S19C0.c ⟨⟨false, 56974388234613019⟩, ⟨false, 56974388234613021⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S19C0.highPanels = []))))))))
    prawitzN15To19S19C0_fin

theorem prawitzN15To19Strip19_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip19 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip19_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip19 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip19_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S19C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S19C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S20C0_jsq :
    cellJsquareDI ⟨403, 250⟩ prawitzN15To19S20C0.zetaLo = some ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S20C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S20C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 8814826092522232⟩, ⟨false, 108019433000133621⟩), (⟨false, 9182432609782946⟩, ⟨false, 106723736067799845⟩), (⟨false, 9529383872589566⟩, ⟨false, 105459119192492017⟩), (⟨false, 9856663209906292⟩, ⟨false, 104224657710107037⟩), (⟨false, 10165202788745764⟩, ⟨false, 103019459143527675⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S20C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S20C0.lowPanels =
      [some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 23912121080136060⟩, ⟨false, 31234040046571583⟩), (⟨false, 22751774312763896⟩, ⟨false, 28543999816514659⟩), (⟨false, 21623244024277360⟩, ⟨false, 26134169874684185⟩), (⟨false, 20534396964856907⟩, ⟨false, 23969502756086766⟩), (⟨false, 19490072437577547⟩, ⟨false, 22020042331642713⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S20C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S20C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1473, 2048⟩, [⟨false, 2707583139017222⟩, ⟨false, 2049062418423924⟩, ⟨false, 1556746850574261⟩, ⟨false, 1187166322402875⟩, ⟨false, 908604118993532⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S20C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S20C0.highPanels =
      [some ⟨⟨1473, 2048⟩, ⟨1023, 1024⟩, [⟨false, 15184017373407067⟩, ⟨false, 14416870671417670⟩, ⟨false, 13719888923318214⟩, ⟨false, 13084813913545701⟩, ⟨false, 12504285746748357⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S20C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨393, 250⟩ ⟨403, 250⟩ ⟨82177, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S20C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 8814826092522232⟩, ⟨false, 108019433000133621⟩), (⟨false, 9182432609782946⟩, ⟨false, 106723736067799845⟩), (⟨false, 9529383872589566⟩, ⟨false, 105459119192492017⟩), (⟨false, 9856663209906292⟩, ⟨false, 104224657710107037⟩), (⟨false, 10165202788745764⟩, ⟨false, 103019459143527675⟩)]⟩,
      some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 23912121080136060⟩, ⟨false, 31234040046571583⟩), (⟨false, 22751774312763896⟩, ⟨false, 28543999816514659⟩), (⟨false, 21623244024277360⟩, ⟨false, 26134169874684185⟩), (⟨false, 20534396964856907⟩, ⟨false, 23969502756086766⟩), (⟨false, 19490072437577547⟩, ⟨false, 22020042331642713⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1473, 2048⟩, [⟨false, 2707583139017222⟩, ⟨false, 2049062418423924⟩, ⟨false, 1556746850574261⟩, ⟨false, 1187166322402875⟩, ⟨false, 908604118993532⟩]⟩,
      some ⟨⟨1473, 2048⟩, ⟨1023, 1024⟩, [⟨false, 15184017373407067⟩, ⟨false, 14416870671417670⟩, ⟨false, 13719888923318214⟩, ⟨false, 13084813913545701⟩, ⟨false, 12504285746748357⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S20C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨393, 250⟩ ⟨403, 250⟩ ⟨82177, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S20C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S20C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S20C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S20C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S20C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S20C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S20C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S20C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S20C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨403, 250⟩ prawitzN15To19S20C0.hHi prawitzN15To19S20C0.c ⟨⟨false, 61592847945502670⟩, ⟨false, 61592847945502671⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S20C0.highPanels = []))))))
    prawitzN15To19S20C0_fin

theorem prawitzN15To19Strip20_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip20 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip20_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip20 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip20_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S20C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S20C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S21C0_jsq :
    cellJsquareDI ⟨413, 250⟩ prawitzN15To19S21C0.zetaLo = some ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S21C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S21C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1369, 7680⟩, [(⟨false, 19237729256960671⟩, ⟨false, 129752634284627333⟩), (⟨false, 19642949593102962⟩, ⟨false, 127202958420608793⟩), (⟨false, 19990332465296999⟩, ⟨false, 124764176048307260⟩), (⟨false, 20285628691345938⟩, ⟨false, 122430054285130220⟩), (⟨false, 20534015653899419⟩, ⟨false, 120194761132704352⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S21C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S21C0.lowPanels =
      [some ⟨⟨1369, 7680⟩, ⟨3, 10⟩, [(⟨false, 15155959872908970⟩, ⟨false, 11588644316053972⟩), (⟨false, 13992080218876292⟩, ⟨false, 10116333052609645⟩), (⟨false, 12889451153949903⟩, ⟨false, 8844147068313659⟩), (⟨false, 11852637777492309⟩, ⟨false, 7742904834143456⟩), (⟨false, 10883458443367256⟩, ⟨false, 6787978429986746⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S21C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S21C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3193, 4096⟩, [⟨false, 5205082165331552⟩, ⟨false, 4170151240829744⟩, ⟨false, 3360421818072481⟩, ⟨false, 2722878046454022⟩, ⟨false, 2217807692961978⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S21C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S21C0.highPanels =
      [some ⟨⟨3193, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13669533658257118⟩, ⟨false, 13143378818923367⟩, ⟨false, 12651444318076928⟩, ⟨false, 12192052695946863⟩, ⟨false, 11761758353673323⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S21C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨403, 250⟩ ⟨413, 250⟩ ⟨162353, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S21C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1369, 7680⟩, [(⟨false, 19237729256960671⟩, ⟨false, 129752634284627333⟩), (⟨false, 19642949593102962⟩, ⟨false, 127202958420608793⟩), (⟨false, 19990332465296999⟩, ⟨false, 124764176048307260⟩), (⟨false, 20285628691345938⟩, ⟨false, 122430054285130220⟩), (⟨false, 20534015653899419⟩, ⟨false, 120194761132704352⟩)]⟩,
      some ⟨⟨1369, 7680⟩, ⟨3, 10⟩, [(⟨false, 15155959872908970⟩, ⟨false, 11588644316053972⟩), (⟨false, 13992080218876292⟩, ⟨false, 10116333052609645⟩), (⟨false, 12889451153949903⟩, ⟨false, 8844147068313659⟩), (⟨false, 11852637777492309⟩, ⟨false, 7742904834143456⟩), (⟨false, 10883458443367256⟩, ⟨false, 6787978429986746⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3193, 4096⟩, [⟨false, 5205082165331552⟩, ⟨false, 4170151240829744⟩, ⟨false, 3360421818072481⟩, ⟨false, 2722878046454022⟩, ⟨false, 2217807692961978⟩]⟩,
      some ⟨⟨3193, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13669533658257118⟩, ⟨false, 13143378818923367⟩, ⟨false, 12651444318076928⟩, ⟨false, 12192052695946863⟩, ⟨false, 11761758353673323⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S21C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨403, 250⟩ ⟨413, 250⟩ ⟨162353, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S21C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S21C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S21C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S21C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S21C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S21C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S21C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S21C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S21C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨413, 250⟩ prawitzN15To19S21C0.hHi prawitzN15To19S21C0.c ⟨⟨false, 66297520851888768⟩, ⟨false, 66297520851888769⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S21C0.highPanels = []))))))
    prawitzN15To19S21C0_fin

theorem prawitzN15To19Strip21_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip21 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip21_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip21 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip21_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S21C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S21C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S22C0_jsq :
    cellJsquareDI ⟨423, 250⟩ prawitzN15To19S22C0.zetaLo = some ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S22C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S22C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 21001409881879836⟩, ⟨false, 130898956978220109⟩), (⟨false, 21402760422129983⟩, ⟨false, 128246804744319924⟩), (⟨false, 21740846641933413⟩, ⟨false, 125714765869943732⟩), (⟨false, 22022245834166990⟩, ⟨false, 123295786629128587⟩), (⟨false, 22252936205944940⟩, ⟨false, 120983266471213971⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S22C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S22C0.lowPanels =
      [some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 14906619240329854⟩, ⟨false, 10437250971614318⟩), (⟨false, 13722841586996278⟩, ⟨false, 9068001738502226⟩), (⟨false, 12604199724592842⟩, ⟨false, 7889714031470354⟩), (⟨false, 11555043025922318⟩, ⟨false, 6874016436922134⟩), (⟨false, 10556944591587798⟩, ⟨false, 5997019059598076⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S22C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S22C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1707, 2048⟩, [⟨false, 10517377312240725⟩, ⟨false, 9033054642426250⟩, ⟨false, 7820055135387499⟩, ⟨false, 6819755183793032⟩, ⟨false, 5987560937979071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S22C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S22C0.highPanels =
      [some ⟨⟨1707, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11763594611226967⟩, ⟨false, 11547504597989256⟩, ⟨false, 11338708102454580⟩, ⟨false, 11136929313885284⟩, ⟨false, 10943110911581592⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S22C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨413, 250⟩ ⟨423, 250⟩ ⟨400971, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S22C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 21001409881879836⟩, ⟨false, 130898956978220109⟩), (⟨false, 21402760422129983⟩, ⟨false, 128246804744319924⟩), (⟨false, 21740846641933413⟩, ⟨false, 125714765869943732⟩), (⟨false, 22022245834166990⟩, ⟨false, 123295786629128587⟩), (⟨false, 22252936205944940⟩, ⟨false, 120983266471213971⟩)]⟩,
      some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 14906619240329854⟩, ⟨false, 10437250971614318⟩), (⟨false, 13722841586996278⟩, ⟨false, 9068001738502226⟩), (⟨false, 12604199724592842⟩, ⟨false, 7889714031470354⟩), (⟨false, 11555043025922318⟩, ⟨false, 6874016436922134⟩), (⟨false, 10556944591587798⟩, ⟨false, 5997019059598076⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1707, 2048⟩, [⟨false, 10517377312240725⟩, ⟨false, 9033054642426250⟩, ⟨false, 7820055135387499⟩, ⟨false, 6819755183793032⟩, ⟨false, 5987560937979071⟩]⟩,
      some ⟨⟨1707, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11763594611226967⟩, ⟨false, 11547504597989256⟩, ⟨false, 11338708102454580⟩, ⟨false, 11136929313885284⟩, ⟨false, 10943110911581592⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S22C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨413, 250⟩ ⟨423, 250⟩ ⟨400971, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S22C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S22C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S22C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S22C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S22C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S22C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S22C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S22C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S22C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨423, 250⟩ prawitzN15To19S22C0.hHi prawitzN15To19S22C0.c ⟨⟨false, 71088916711961738⟩, ⟨false, 71088916711961740⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S22C0.highPanels = []))))))
    prawitzN15To19S22C0_fin

theorem prawitzN15To19Strip22_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip22 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip22_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip22 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip22_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S22C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S22C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S23C0_jsq :
    cellJsquareDI ⟨433, 250⟩ prawitzN15To19S23C0.zetaLo = some ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S23C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S23C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 21843588795818860⟩, ⟨false, 130898585182889940⟩), (⟨false, 22262803457311011⟩, ⟨false, 128246423090282100⟩), (⟨false, 22616170650239529⟩, ⟨false, 125714375595104849⟩), (⟨false, 22910515950447668⟩, ⟨false, 123295389009442480⟩), (⟨false, 23152044121372400⟩, ⟨false, 120982862795751041⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S23C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S23C0.lowPanels =
      [some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 15609093540196867⟩, ⟨false, 10437250971614318⟩), (⟨false, 14380185331659170⟩, ⟨false, 9068001738502226⟩), (⟨false, 13217411385902310⟩, ⟨false, 7889714031470354⟩), (⟨false, 12112773121829760⟩, ⟨false, 6874016436922134⟩), (⟨false, 11068907064390030⟩, ⟨false, 5997019059598076⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S23C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S23C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3393, 4096⟩, [⟨false, 12350442363951482⟩, ⟨false, 10704131646217361⟩, ⟨false, 9349710216422528⟩, ⟨false, 8225391298084495⟩, ⟨false, 7283867745933595⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S23C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S23C0.highPanels =
      [some ⟨⟨3393, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13264060760805436⟩, ⟨false, 13064224074653745⟩, ⟨false, 12870299686949517⟩, ⟨false, 12682088659741607⟩, ⟨false, 12499399253891613⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S23C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨423, 250⟩ ⟨433, 250⟩ ⟨792299, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S23C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 21843588795818860⟩, ⟨false, 130898585182889940⟩), (⟨false, 22262803457311011⟩, ⟨false, 128246423090282100⟩), (⟨false, 22616170650239529⟩, ⟨false, 125714375595104849⟩), (⟨false, 22910515950447668⟩, ⟨false, 123295389009442480⟩), (⟨false, 23152044121372400⟩, ⟨false, 120982862795751041⟩)]⟩,
      some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 15609093540196867⟩, ⟨false, 10437250971614318⟩), (⟨false, 14380185331659170⟩, ⟨false, 9068001738502226⟩), (⟨false, 13217411385902310⟩, ⟨false, 7889714031470354⟩), (⟨false, 12112773121829760⟩, ⟨false, 6874016436922134⟩), (⟨false, 11068907064390030⟩, ⟨false, 5997019059598076⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3393, 4096⟩, [⟨false, 12350442363951482⟩, ⟨false, 10704131646217361⟩, ⟨false, 9349710216422528⟩, ⟨false, 8225391298084495⟩, ⟨false, 7283867745933595⟩]⟩,
      some ⟨⟨3393, 4096⟩, ⟨1023, 1024⟩, [⟨false, 13264060760805436⟩, ⟨false, 13064224074653745⟩, ⟨false, 12870299686949517⟩, ⟨false, 12682088659741607⟩, ⟨false, 12499399253891613⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S23C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨423, 250⟩ ⟨433, 250⟩ ⟨792299, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S23C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S23C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S23C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S23C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S23C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S23C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S23C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S23C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S23C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨433, 250⟩ prawitzN15To19S23C0.hHi prawitzN15To19S23C0.c ⟨⟨false, 75967480550732209⟩, ⟨false, 75967480550732210⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S23C0.highPanels = []))))))
    prawitzN15To19S23C0_fin

theorem prawitzN15To19Strip23_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip23 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip23_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip23 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip23_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S23C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S23C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S24C0_jsq :
    cellJsquareDI ⟨443, 250⟩ prawitzN15To19S24C0.zetaLo = some ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S24C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S24C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 22682735990144652⟩, ⟨false, 130898585182889940⟩), (⟨false, 23119924260943932⟩, ⟨false, 128246423090282100⟩), (⟨false, 23488688569420032⟩, ⟨false, 125714375595104849⟩), (⟨false, 23796100439368062⟩, ⟨false, 123295389009442480⟩), (⟨false, 24048589116994743⟩, ⟨false, 120982862795751041⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S24C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S24C0.lowPanels =
      [some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 16349939904082264⟩, ⟨false, 10437250971614318⟩), (⟨false, 15073169021309698⟩, ⟨false, 9068001738502226⟩), (⟨false, 13863596207198466⟩, ⟨false, 7889714031470354⟩), (⟨false, 12704378344309102⟩, ⟨false, 6874016436922134⟩), (⟨false, 11617847592134084⟩, ⟨false, 5997019059598076⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S24C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S24C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨793, 1024⟩, [⟨false, 9321606988759238⟩, ⟨false, 7774372798796766⟩, ⟨false, 6524962199937605⟩, ⟨false, 5509410919030787⟩, ⟨false, 4678545401053387⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S24C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S24C0.highPanels =
      [some ⟨⟨793, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19571537431230624⟩, ⟨false, 19128264573160668⟩, ⟨false, 18707077915809694⟩, ⟨false, 18306036595226041⟩, ⟨false, 17924064469937983⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S24C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨433, 250⟩ ⟨443, 250⟩ ⟨78283, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S24C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨293, 1600⟩, [(⟨false, 22682735990144652⟩, ⟨false, 130898585182889940⟩), (⟨false, 23119924260943932⟩, ⟨false, 128246423090282100⟩), (⟨false, 23488688569420032⟩, ⟨false, 125714375595104849⟩), (⟨false, 23796100439368062⟩, ⟨false, 123295389009442480⟩), (⟨false, 24048589116994743⟩, ⟨false, 120982862795751041⟩)]⟩,
      some ⟨⟨293, 1600⟩, ⟨3, 10⟩, [(⟨false, 16349939904082264⟩, ⟨false, 10437250971614318⟩), (⟨false, 15073169021309698⟩, ⟨false, 9068001738502226⟩), (⟨false, 13863596207198466⟩, ⟨false, 7889714031470354⟩), (⟨false, 12704378344309102⟩, ⟨false, 6874016436922134⟩), (⟨false, 11617847592134084⟩, ⟨false, 5997019059598076⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨793, 1024⟩, [⟨false, 9321606988759238⟩, ⟨false, 7774372798796766⟩, ⟨false, 6524962199937605⟩, ⟨false, 5509410919030787⟩, ⟨false, 4678545401053387⟩]⟩,
      some ⟨⟨793, 1024⟩, ⟨1023, 1024⟩, [⟨false, 19571537431230624⟩, ⟨false, 19128264573160668⟩, ⟨false, 18707077915809694⟩, ⟨false, 18306036595226041⟩, ⟨false, 17924064469937983⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S24C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨433, 250⟩ ⟨443, 250⟩ ⟨78283, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S24C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S24C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S24C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S24C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S24C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S24C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S24C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S24C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S24C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨443, 250⟩ prawitzN15To19S24C0.hHi prawitzN15To19S24C0.c ⟨⟨false, 80933846745195653⟩, ⟨false, 80933846745195654⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S24C0.highPanels = []))))))
    prawitzN15To19S24C0_fin

theorem prawitzN15To19Strip24_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip24 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip24_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip24 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip24_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S24C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S24C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S25C0_jsq :
    cellJsquareDI ⟨453, 250⟩ prawitzN15To19S25C0.zetaLo = some ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S25C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S25C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 14617605055966307⟩, ⟨false, 118491113631781318⟩), (⟨false, 15128136616295269⟩, ⟨false, 116736537126620643⟩), (⟨false, 15599213265064099⟩, ⟨false, 115035764035758517⟩), (⟨false, 16033289082876954⟩, ⟨false, 113386685448894779⟩), (⟨false, 16432690839213499⟩, ⟨false, 111787320993802393⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S25C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S25C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 25823760882316206⟩, ⟨false, 22845524166545609⟩), (⟨false, 24421023617980626⟩, ⟨false, 20577911347985631⟩), (⟨false, 23055041308024327⟩, ⟨false, 18567501729121145⟩), (⟨false, 21709449399362566⟩, ⟨false, 16780947846828575⟩), (⟨false, 20404017550387540⟩, ⟨false, 15189765227475094⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S25C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S25C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨687, 1024⟩, [⟨false, 5043031337323847⟩, ⟨false, 3935142066572921⟩, ⟨false, 3079257511545988⟩, ⟨false, 2416443916409996⟩, ⟨false, 1901863202016448⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S25C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S25C0.highPanels =
      [some ⟨⟨687, 1024⟩, ⟨1023, 1024⟩, [⟨false, 27308260160079317⟩, ⟨false, 26281341615029188⟩, ⟨false, 25338828266344913⟩, ⟨false, 24472232211039133⟩, ⟨false, 23674021093586211⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S25C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨443, 250⟩ ⟨453, 250⟩ ⟨386767, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S25C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 14617605055966307⟩, ⟨false, 118491113631781318⟩), (⟨false, 15128136616295269⟩, ⟨false, 116736537126620643⟩), (⟨false, 15599213265064099⟩, ⟨false, 115035764035758517⟩), (⟨false, 16033289082876954⟩, ⟨false, 113386685448894779⟩), (⟨false, 16432690839213499⟩, ⟨false, 111787320993802393⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 25823760882316206⟩, ⟨false, 22845524166545609⟩), (⟨false, 24421023617980626⟩, ⟨false, 20577911347985631⟩), (⟨false, 23055041308024327⟩, ⟨false, 18567501729121145⟩), (⟨false, 21709449399362566⟩, ⟨false, 16780947846828575⟩), (⟨false, 20404017550387540⟩, ⟨false, 15189765227475094⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨687, 1024⟩, [⟨false, 5043031337323847⟩, ⟨false, 3935142066572921⟩, ⟨false, 3079257511545988⟩, ⟨false, 2416443916409996⟩, ⟨false, 1901863202016448⟩]⟩,
      some ⟨⟨687, 1024⟩, ⟨1023, 1024⟩, [⟨false, 27308260160079317⟩, ⟨false, 26281341615029188⟩, ⟨false, 25338828266344913⟩, ⟨false, 24472232211039133⟩, ⟨false, 23674021093586211⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S25C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨443, 250⟩ ⟨453, 250⟩ ⟨386767, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S25C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S25C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S25C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S25C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S25C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S25C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S25C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S25C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S25C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨453, 250⟩ prawitzN15To19S25C0.hHi prawitzN15To19S25C0.c ⟨⟨false, 85988381434559024⟩, ⟨false, 85988381434559025⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S25C0.highPanels = []))))))
    prawitzN15To19S25C0_fin

theorem prawitzN15To19Strip25_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip25 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip25_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip25 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip25_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S25C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S25C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S26C0_jsq :
    cellJsquareDI ⟨463, 250⟩ prawitzN15To19S26C0.zetaLo = some ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S26C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S26C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1409, 12800⟩, [(⟨false, 8181090439402949⟩, ⟨false, 101493582778252525⟩), (⟨false, 8564776882858717⟩, ⟨false, 100497883823338406⟩), (⟨false, 8932208159328890⟩, ⟨false, 99521273189827900⟩), (⟨false, 9283977755011403⟩, ⟨false, 98563348486362448⟩), (⟨false, 9620657772859682⟩, ⟨false, 97623623083436586⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S26C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S26C0.lowPanels =
      [some ⟨⟨1409, 12800⟩, ⟨3, 10⟩, [(⟨false, 33530269890336408⟩, ⟨false, 39824256216853705⟩), (⟨false, 32209641720850576⟩, ⟨false, 36797347532740385⟩), (⟨false, 30872254626898126⟩, ⟨false, 34062450817247712⟩), (⟨false, 29556095644522690⟩, ⟨false, 31584583899071492⟩), (⟨false, 28289922434516665⟩, ⟨false, 29333705136512962⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S26C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S26C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨2477, 4096⟩, [⟨false, 4264162577984989⟩, ⟨false, 3288796784966431⟩, ⟨false, 2540885916818375⟩, ⟨false, 1966591116275314⟩, ⟨false, 1524975646135545⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S26C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S26C0.highPanels =
      [some ⟨⟨2477, 4096⟩, ⟨1023, 1024⟩, [⟨false, 31731270941727364⟩, ⟨false, 30427594486563564⟩, ⟨false, 29251358944600632⟩, ⟨false, 28186298075978227⟩, ⟨false, 27218539986619097⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S26C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨453, 250⟩ ⟨463, 250⟩ ⟨764407, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S26C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1409, 12800⟩, [(⟨false, 8181090439402949⟩, ⟨false, 101493582778252525⟩), (⟨false, 8564776882858717⟩, ⟨false, 100497883823338406⟩), (⟨false, 8932208159328890⟩, ⟨false, 99521273189827900⟩), (⟨false, 9283977755011403⟩, ⟨false, 98563348486362448⟩), (⟨false, 9620657772859682⟩, ⟨false, 97623623083436586⟩)]⟩,
      some ⟨⟨1409, 12800⟩, ⟨3, 10⟩, [(⟨false, 33530269890336408⟩, ⟨false, 39824256216853705⟩), (⟨false, 32209641720850576⟩, ⟨false, 36797347532740385⟩), (⟨false, 30872254626898126⟩, ⟨false, 34062450817247712⟩), (⟨false, 29556095644522690⟩, ⟨false, 31584583899071492⟩), (⟨false, 28289922434516665⟩, ⟨false, 29333705136512962⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨2477, 4096⟩, [⟨false, 4264162577984989⟩, ⟨false, 3288796784966431⟩, ⟨false, 2540885916818375⟩, ⟨false, 1966591116275314⟩, ⟨false, 1524975646135545⟩]⟩,
      some ⟨⟨2477, 4096⟩, ⟨1023, 1024⟩, [⟨false, 31731270941727364⟩, ⟨false, 30427594486563564⟩, ⟨false, 29251358944600632⟩, ⟨false, 28186298075978227⟩, ⟨false, 27218539986619097⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S26C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨453, 250⟩ ⟨463, 250⟩ ⟨764407, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S26C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S26C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S26C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S26C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S26C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S26C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S26C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S26C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S26C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨463, 250⟩ prawitzN15To19S26C0.hHi prawitzN15To19S26C0.c ⟨⟨false, 91131589486992261⟩, ⟨false, 91131589486992262⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S26C0.highPanels = []))))))
    prawitzN15To19S26C0_fin

theorem prawitzN15To19Strip26_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip26 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip26_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip26 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip26_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S26C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S26C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S27C0_jsq :
    cellJsquareDI ⟨234, 125⟩ prawitzN15To19S27C0.zetaLo = some ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S27C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S27C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨97, 448⟩, [(⟨false, 32264346536044397⟩, ⟨false, 136619154206537135⟩), (⟨false, 32477127783388182⟩, ⟨false, 133360463822362548⟩), (⟨false, 32602193836970603⟩, ⟨false, 130287654296013749⟩), (⟨false, 32652836811303429⟩, ⟨false, 127386448278486421⟩), (⟨false, 32640615351245429⟩, ⟨false, 124643867506103468⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S27C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S27C0.lowPanels =
      [some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 11431213790314905⟩, ⟨false, 4754042798667020⟩), (⟨false, 10319209381281269⟩, ⟨false, 3993912048598988⟩), (⟨false, 9273856024869663⟩, ⟨false, 3358880469640107⟩), (⟨false, 8266485548870180⟩, ⟨false, 2827754251708604⟩), (⟨false, 7364319347335828⟩, ⟨false, 2383033709037717⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S27C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S27C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1785, 2048⟩, [⟨false, 29180899653318625⟩, ⟨false, 26812837800194589⟩, ⟨false, 24807463351806744⟩, ⟨false, 23094166361855883⟩, ⟨false, 21617585633977412⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S27C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S27C0.highPanels =
      [some ⟨⟨1785, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S27C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨463, 250⟩ ⟨234, 125⟩ ⟨151981, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S27C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨97, 448⟩, [(⟨false, 32264346536044397⟩, ⟨false, 136619154206537135⟩), (⟨false, 32477127783388182⟩, ⟨false, 133360463822362548⟩), (⟨false, 32602193836970603⟩, ⟨false, 130287654296013749⟩), (⟨false, 32652836811303429⟩, ⟨false, 127386448278486421⟩), (⟨false, 32640615351245429⟩, ⟨false, 124643867506103468⟩)]⟩,
      some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 11431213790314905⟩, ⟨false, 4754042798667020⟩), (⟨false, 10319209381281269⟩, ⟨false, 3993912048598988⟩), (⟨false, 9273856024869663⟩, ⟨false, 3358880469640107⟩), (⟨false, 8266485548870180⟩, ⟨false, 2827754251708604⟩), (⟨false, 7364319347335828⟩, ⟨false, 2383033709037717⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1785, 2048⟩, [⟨false, 29180899653318625⟩, ⟨false, 26812837800194589⟩, ⟨false, 24807463351806744⟩, ⟨false, 23094166361855883⟩, ⟨false, 21617585633977412⟩]⟩,
      some ⟨⟨1785, 2048⟩, ⟨1023, 1024⟩, [⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩, ⟨false, 9578355774298755⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S27C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨463, 250⟩ ⟨234, 125⟩ ⟨151981, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S27C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S27C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S27C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S27C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S27C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S27C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S27C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S27C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S27C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨234, 125⟩ prawitzN15To19S27C0.hHi prawitzN15To19S27C0.c ⟨⟨false, 93736630122205407⟩, ⟨false, 93736630122205408⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S27C0.highPanels = []))))))
    prawitzN15To19S27C0_fin

theorem prawitzN15To19Strip27_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip27 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip27_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip27 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip27_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S27C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S27C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S28C0_jsq :
    cellJsquareDI ⟨19, 10⟩ prawitzN15To19S28C0.zetaLo = some ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S28C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S28C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 18300152611231729⟩, ⟨false, 122490069401649958⟩), (⟨false, 18868894357663168⟩, ⟨false, 120490074061288001⟩), (⟨false, 19385584750552091⟩, ⟨false, 118559042364212023⟩), (⟨false, 19853903537117038⟩, ⟨false, 116693972943807966⟩), (⟨false, 20277313788238748⟩, ⟨false, 114891993780838904⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S28C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S28C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 25735485795406158⟩, ⟨false, 18840029201147166⟩), (⟨false, 24204459131531011⟩, ⟨false, 16818438695499326⟩), (⟨false, 22675025937253954⟩, ⟨false, 15038983659267063⟩), (⟨false, 21223789049614783⟩, ⟨false, 13469239704726139⟩), (⟨false, 19844935430966466⟩, ⟨false, 12081587778322267⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S28C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S28C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨1491, 2048⟩, [⟨false, 11355876976985628⟩, ⟨false, 9487618401629763⟩, ⟨false, 7967103387029385⟩, ⟨false, 6723688463718325⟩, ⟨false, 5701930932232302⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S28C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S28C0.highPanels =
      [some ⟨⟨1491, 2048⟩, ⟨1023, 1024⟩, [⟨false, 29629146976851058⟩, ⟨false, 29022382046633883⟩, ⟨false, 28443943251997764⟩, ⟨false, 27892258440062282⟩, ⟨false, 27365851585241179⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S28C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨234, 125⟩ ⟨19, 10⟩ ⟨94209, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S28C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 18300152611231729⟩, ⟨false, 122490069401649958⟩), (⟨false, 18868894357663168⟩, ⟨false, 120490074061288001⟩), (⟨false, 19385584750552091⟩, ⟨false, 118559042364212023⟩), (⟨false, 19853903537117038⟩, ⟨false, 116693972943807966⟩), (⟨false, 20277313788238748⟩, ⟨false, 114891993780838904⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 25735485795406158⟩, ⟨false, 18840029201147166⟩), (⟨false, 24204459131531011⟩, ⟨false, 16818438695499326⟩), (⟨false, 22675025937253954⟩, ⟨false, 15038983659267063⟩), (⟨false, 21223789049614783⟩, ⟨false, 13469239704726139⟩), (⟨false, 19844935430966466⟩, ⟨false, 12081587778322267⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨1491, 2048⟩, [⟨false, 11355876976985628⟩, ⟨false, 9487618401629763⟩, ⟨false, 7967103387029385⟩, ⟨false, 6723688463718325⟩, ⟨false, 5701930932232302⟩]⟩,
      some ⟨⟨1491, 2048⟩, ⟨1023, 1024⟩, [⟨false, 29629146976851058⟩, ⟨false, 29022382046633883⟩, ⟨false, 28443943251997764⟩, ⟨false, 27892258440062282⟩, ⟨false, 27365851585241179⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S28C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨234, 125⟩ ⟨19, 10⟩ ⟨94209, 125000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S28C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S28C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S28C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S28C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S28C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S28C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S28C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S28C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S28C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨19, 10⟩ prawitzN15To19S28C0.hHi prawitzN15To19S28C0.c ⟨⟨false, 97421179114667746⟩, ⟨false, 97421179114667747⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S28C0.highPanels = []))))))
    prawitzN15To19S28C0_fin

theorem prawitzN15To19Strip28_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip28 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip28_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip28 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip28_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S28C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S28C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
