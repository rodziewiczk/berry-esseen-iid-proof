module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN15To19

/-!
# Kernel Verification Slice `PrawitzN15To19Checks01` for n = 15..19 on [33/25, 19/10]

Verifies strips `prawitzN15To19Strip07` through `prawitzN15To19Strip16` (`10` cells,
`670` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN15To19S07C0_jsq :
    cellJsquareDI ⟨681, 500⟩ prawitzN15To19S07C0.zetaLo = some ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S07C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3113, 64000⟩, [(⟨false, 716089321854195⟩, ⟨false, 51402827096402592⟩), (⟨false, 760199037433484⟩, ⟨false, 51261302419422460⟩), (⟨false, 803877987867008⟩, ⟨false, 51120481277454013⟩), (⟨false, 847130061819898⟩, ⟨false, 50980359478540128⟩), (⟨false, 889959113986746⟩, ⟨false, 50840932857977648⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S07C0.lowPanels =
      [some ⟨⟨3113, 64000⟩, ⟨1867, 16000⟩, [(⟨false, 6112929652794447⟩, ⟨false, 49893298532485868⟩), (⟨false, 6333950428617916⟩, ⟨false, 48727497851392832⟩), (⟨false, 6538159287056379⟩, ⟨false, 47594976396947773⟩), (⟨false, 6726456287845620⟩, ⟨false, 46494638623235718⟩), (⟨false, 6899697282326158⟩, ⟨false, 45425433125014668⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S07C0.lowPanels =
      [some ⟨⟨1867, 16000⟩, ⟨911, 5120⟩, [(⟨false, 8316488563649156⟩, ⟨false, 19458086950756713⟩), (⟨false, 8208490447816822⟩, ⟨false, 18079132393225126⟩), (⟨false, 8072929538606416⟩, ⟨false, 16803224331600984⟩), (⟨false, 7914755532438327⟩, ⟨false, 15622263521559853⟩), (⟨false, 7738283311947824⟩, ⟨false, 14528816912329499⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S07C0.lowPanels =
      [some ⟨⟨911, 5120⟩, ⟨7, 25⟩, [(⟨false, 7826797925482214⟩, ⟨false, 6911064322562117⟩), (⟨false, 7042801765957407⟩, ⟨false, 5894644762686278⟩), (⟨false, 6324413283326257⟩, ⟨false, 5035275489984130⟩), (⟨false, 5669945879799097⟩, ⟨false, 4307395102398443⟩), (⟨false, 5076445926348267⟩, ⟨false, 3689823613839170⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S07C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨6971, 12800⟩, [⟨false, 660930906506687⟩, ⟨false, 473556514240504⟩, ⟨false, 340604810498001⟩, ⟨false, 245817188187907⟩, ⟨false, 177950679012419⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S07C0.highPanels =
      [some ⟨⟨6971, 12800⟩, ⟨799, 1024⟩, [⟨false, 1034113095642582⟩, ⟨false, 821486704695078⟩, ⟨false, 655473907406417⟩, ⟨false, 525066595868006⟩, ⟨false, 422076068759815⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S07C0.highPanels =
      [some ⟨⟨799, 1024⟩, ⟨985, 1024⟩, [⟨false, 10063933639894652⟩, ⟨false, 9554080568861098⟩, ⟨false, 9084254155539622⟩, ⟨false, 8650678485616306⟩, ⟨false, 8249890918885441⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_high3 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S07C0.highPanels =
      [some ⟨⟨985, 1024⟩, ⟨1023, 1024⟩, [⟨false, 825535761373188⟩, ⟨false, 824852144115875⟩, ⟨false, 824169117745309⟩, ⟨false, 823486681750754⟩, ⟨false, 822804835621918⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S07C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨169, 125⟩ ⟨681, 500⟩ ⟨888637, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S07C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨3113, 64000⟩, [(⟨false, 716089321854195⟩, ⟨false, 51402827096402592⟩), (⟨false, 760199037433484⟩, ⟨false, 51261302419422460⟩), (⟨false, 803877987867008⟩, ⟨false, 51120481277454013⟩), (⟨false, 847130061819898⟩, ⟨false, 50980359478540128⟩), (⟨false, 889959113986746⟩, ⟨false, 50840932857977648⟩)]⟩,
      some ⟨⟨3113, 64000⟩, ⟨1867, 16000⟩, [(⟨false, 6112929652794447⟩, ⟨false, 49893298532485868⟩), (⟨false, 6333950428617916⟩, ⟨false, 48727497851392832⟩), (⟨false, 6538159287056379⟩, ⟨false, 47594976396947773⟩), (⟨false, 6726456287845620⟩, ⟨false, 46494638623235718⟩), (⟨false, 6899697282326158⟩, ⟨false, 45425433125014668⟩)]⟩,
      some ⟨⟨1867, 16000⟩, ⟨911, 5120⟩, [(⟨false, 8316488563649156⟩, ⟨false, 19458086950756713⟩), (⟨false, 8208490447816822⟩, ⟨false, 18079132393225126⟩), (⟨false, 8072929538606416⟩, ⟨false, 16803224331600984⟩), (⟨false, 7914755532438327⟩, ⟨false, 15622263521559853⟩), (⟨false, 7738283311947824⟩, ⟨false, 14528816912329499⟩)]⟩,
      some ⟨⟨911, 5120⟩, ⟨7, 25⟩, [(⟨false, 7826797925482214⟩, ⟨false, 6911064322562117⟩), (⟨false, 7042801765957407⟩, ⟨false, 5894644762686278⟩), (⟨false, 6324413283326257⟩, ⟨false, 5035275489984130⟩), (⟨false, 5669945879799097⟩, ⟨false, 4307395102398443⟩), (⟨false, 5076445926348267⟩, ⟨false, 3689823613839170⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨6971, 12800⟩, [⟨false, 660930906506687⟩, ⟨false, 473556514240504⟩, ⟨false, 340604810498001⟩, ⟨false, 245817188187907⟩, ⟨false, 177950679012419⟩]⟩,
      some ⟨⟨6971, 12800⟩, ⟨799, 1024⟩, [⟨false, 1034113095642582⟩, ⟨false, 821486704695078⟩, ⟨false, 655473907406417⟩, ⟨false, 525066595868006⟩, ⟨false, 422076068759815⟩]⟩,
      some ⟨⟨799, 1024⟩, ⟨985, 1024⟩, [⟨false, 10063933639894652⟩, ⟨false, 9554080568861098⟩, ⟨false, 9084254155539622⟩, ⟨false, 8650678485616306⟩, ⟨false, 8249890918885441⟩]⟩,
      some ⟨⟨985, 1024⟩, ⟨1023, 1024⟩, [⟨false, 825535761373188⟩, ⟨false, 824852144115875⟩, ⟨false, 824169117745309⟩, ⟨false, 823486681750754⟩, ⟨false, 822804835621918⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S07C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨169, 125⟩ ⟨681, 500⟩ ⟨888637, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S07C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S07C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S07C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S07C0.lowPanels = []))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_high2)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S07C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S07C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨681, 500⟩ prawitzN15To19S07C0.hHi prawitzN15To19S07C0.c ⟨⟨false, 34119055636393792⟩, ⟨false, 34119055636393793⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S07C0.highPanels = []))))))))))
    prawitzN15To19S07C0_fin

theorem prawitzN15To19Strip07_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip07 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip07_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip07 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip07_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S07C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S07C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S08C0_jsq :
    cellJsquareDI ⟨343, 250⟩ prawitzN15To19S08C0.zetaLo = some ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S08C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 2336748110837179⟩, ⟨false, 75345074041251917⟩), (⟨false, 2464981287517149⟩, ⟨false, 74888218415384507⟩), (⟨false, 2590171880984976⟩, ⟨false, 74436548528891711⟩), (⟨false, 2712384296995945⟩, ⟨false, 73989993124337986⟩), (⟨false, 2831681628829069⟩, ⟨false, 73548482017543048⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S08C0.lowPanels =
      [some ⟨⟨2711, 35840⟩, ⟨589, 3584⟩, [(⟨false, 10991804126054965⟩, ⟨false, 43789328706239599⟩), (⟨false, 11105070705876117⟩, ⟨false, 41852532458673751⟩), (⟨false, 11180461757907764⟩, ⟨false, 40017052524928636⟩), (⟨false, 11222202878082469⟩, ⟨false, 38276850857923071⟩), (⟨false, 11234110545701636⟩, ⟨false, 36626252706772043⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S08C0.lowPanels =
      [some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 10547678856675125⟩, ⟨false, 10504491530860263⟩), (⟨false, 9585469705078588⟩, ⟨false, 9106720256582975⟩), (⟨false, 8701441493992970⟩, ⟨false, 7910609717799104⟩), (⟨false, 7887383355278791⟩, ⟨false, 6884428392489181⟩), (⟨false, 7146055836707040⟩, ⟨false, 6001882082273090⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S08C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨2673, 4096⟩, [⟨false, 471731026169013⟩, ⟨false, 328312040499229⟩, ⟨false, 229805672837510⟩, ⟨false, 161722974939026⟩, ⟨false, 114389747774530⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S08C0.highPanels =
      [some ⟨⟨2673, 4096⟩, ⟨3837, 4096⟩, [⟨false, 8628436834003369⟩, ⟨false, 7959731723894463⟩, ⟨false, 7370941405197736⟩, ⟨false, 6849394562791343⟩, ⟨false, 6384531163097625⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S08C0.highPanels =
      [some ⟨⟨3837, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2063126219085015⟩, ⟨false, 2048144083322638⟩, ⟨false, 2033309741732693⟩, ⟨false, 2018621586282810⟩, ⟨false, 2004078027206483⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S08C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨681, 500⟩ ⟨343, 250⟩ ⟨221453, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S08C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2711, 35840⟩, [(⟨false, 2336748110837179⟩, ⟨false, 75345074041251917⟩), (⟨false, 2464981287517149⟩, ⟨false, 74888218415384507⟩), (⟨false, 2590171880984976⟩, ⟨false, 74436548528891711⟩), (⟨false, 2712384296995945⟩, ⟨false, 73989993124337986⟩), (⟨false, 2831681628829069⟩, ⟨false, 73548482017543048⟩)]⟩,
      some ⟨⟨2711, 35840⟩, ⟨589, 3584⟩, [(⟨false, 10991804126054965⟩, ⟨false, 43789328706239599⟩), (⟨false, 11105070705876117⟩, ⟨false, 41852532458673751⟩), (⟨false, 11180461757907764⟩, ⟨false, 40017052524928636⟩), (⟨false, 11222202878082469⟩, ⟨false, 38276850857923071⟩), (⟨false, 11234110545701636⟩, ⟨false, 36626252706772043⟩)]⟩,
      some ⟨⟨589, 3584⟩, ⟨3, 10⟩, [(⟨false, 10547678856675125⟩, ⟨false, 10504491530860263⟩), (⟨false, 9585469705078588⟩, ⟨false, 9106720256582975⟩), (⟨false, 8701441493992970⟩, ⟨false, 7910609717799104⟩), (⟨false, 7887383355278791⟩, ⟨false, 6884428392489181⟩), (⟨false, 7146055836707040⟩, ⟨false, 6001882082273090⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨2673, 4096⟩, [⟨false, 471731026169013⟩, ⟨false, 328312040499229⟩, ⟨false, 229805672837510⟩, ⟨false, 161722974939026⟩, ⟨false, 114389747774530⟩]⟩,
      some ⟨⟨2673, 4096⟩, ⟨3837, 4096⟩, [⟨false, 8628436834003369⟩, ⟨false, 7959731723894463⟩, ⟨false, 7370941405197736⟩, ⟨false, 6849394562791343⟩, ⟨false, 6384531163097625⟩]⟩,
      some ⟨⟨3837, 4096⟩, ⟨1023, 1024⟩, [⟨false, 2063126219085015⟩, ⟨false, 2048144083322638⟩, ⟨false, 2033309741732693⟩, ⟨false, 2018621586282810⟩, ⟨false, 2004078027206483⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S08C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨681, 500⟩ ⟨343, 250⟩ ⟨221453, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S08C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S08C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S08C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S08C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S08C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S08C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨343, 250⟩ prawitzN15To19S08C0.hHi prawitzN15To19S08C0.c ⟨⟨false, 35155173972416656⟩, ⟨false, 35155173972416657⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S08C0.highPanels = []))))))))
    prawitzN15To19S08C0_fin

theorem prawitzN15To19Strip08_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip08 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip08_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip08 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip08_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S08C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S08C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S09C0_jsq :
    cellJsquareDI ⟨691, 500⟩ prawitzN15To19S09C0.zetaLo = some ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S09C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2831132778493451⟩, ⟨false, 79385272969210014⟩), (⟨false, 2981956680573686⟩, ⟨false, 78843152194096441⟩), (⟨false, 3128669178393871⟩, ⟨false, 78308017754018347⟩), (⟨false, 3271369767864555⟩, ⟨false, 77779781576705377⟩), (⟨false, 3410155630569192⟩, ⟨false, 77258321816130701⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S09C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨97, 448⟩, [(⟨false, 16985137965646006⟩, ⟨false, 47513843735737558⟩), (⟨false, 16733050270228914⟩, ⟨false, 44779188315444991⟩), (⟨false, 16443657917233615⟩, ⟨false, 42246856042593313⟩), (⟨false, 16125896124333300⟩, ⟨false, 39898594013266108⟩), (⟨false, 15787158994796710⟩, ⟨false, 37718035239104839⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S09C0.lowPanels =
      [some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 4572347147767425⟩, ⟨false, 2747313119006055⟩), (⟨false, 3942536429657684⟩, ⟨false, 2232692279409760⟩), (⟨false, 3391543401150280⟩, ⟨false, 1816914133045854⟩), (⟨false, 2911932531516216⟩, ⟨false, 1480486739523597⟩), (⟨false, 2487452222175186⟩, ⟨false, 1207867048921091⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S09C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨739, 1024⟩, [⟨false, 725582895954771⟩, ⟨false, 515815732802534⟩, ⟨false, 368631640257458⟩, ⟨false, 264756614567088⟩, ⟨false, 191046380770414⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S09C0.highPanels =
      [some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 11131746658349523⟩, ⟨false, 10482955907418090⟩, ⟨false, 9900880333323684⟩, ⟨false, 9376639437090081⟩, ⟨false, 8903617200010035⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S09C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨343, 250⟩ ⟨691, 500⟩ ⟨883001, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S09C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2831132778493451⟩, ⟨false, 79385272969210014⟩), (⟨false, 2981956680573686⟩, ⟨false, 78843152194096441⟩), (⟨false, 3128669178393871⟩, ⟨false, 78308017754018347⟩), (⟨false, 3271369767864555⟩, ⟨false, 77779781576705377⟩), (⟨false, 3410155630569192⟩, ⟨false, 77258321816130701⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨97, 448⟩, [(⟨false, 16985137965646006⟩, ⟨false, 47513843735737558⟩), (⟨false, 16733050270228914⟩, ⟨false, 44779188315444991⟩), (⟨false, 16443657917233615⟩, ⟨false, 42246856042593313⟩), (⟨false, 16125896124333300⟩, ⟨false, 39898594013266108⟩), (⟨false, 15787158994796710⟩, ⟨false, 37718035239104839⟩)]⟩,
      some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 4572347147767425⟩, ⟨false, 2747313119006055⟩), (⟨false, 3942536429657684⟩, ⟨false, 2232692279409760⟩), (⟨false, 3391543401150280⟩, ⟨false, 1816914133045854⟩), (⟨false, 2911932531516216⟩, ⟨false, 1480486739523597⟩), (⟨false, 2487452222175186⟩, ⟨false, 1207867048921091⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨739, 1024⟩, [⟨false, 725582895954771⟩, ⟨false, 515815732802534⟩, ⟨false, 368631640257458⟩, ⟨false, 264756614567088⟩, ⟨false, 191046380770414⟩]⟩,
      some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 11131746658349523⟩, ⟨false, 10482955907418090⟩, ⟨false, 9900880333323684⟩, ⟨false, 9376639437090081⟩, ⟨false, 8903617200010035⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S09C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨343, 250⟩ ⟨691, 500⟩ ⟨883001, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S09C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S09C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S09C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S09C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S09C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S09C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S09C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S09C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S09C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S09C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S09C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨691, 500⟩ prawitzN15To19S09C0.hHi prawitzN15To19S09C0.c ⟨⟨false, 36196394463855267⟩, ⟨false, 36196394463855268⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S09C0.highPanels = []))))))
    prawitzN15To19S09C0_fin

theorem prawitzN15To19Strip09_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip09 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip09_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip09 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip09_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S09C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S09C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S10C0_jsq :
    cellJsquareDI ⟨174, 125⟩ prawitzN15To19S10C0.zetaLo = some ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S10C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 5153552565997361⟩, ⟨false, 93599707397752634⟩), (⟨false, 5390795376022314⟩, ⟨false, 92652513327534837⟩), (⟨false, 5617476320807316⟩, ⟨false, 91724178422360552⟩), (⟨false, 5833997240698545⟩, ⟨false, 90814196095057354⟩), (⟨false, 6040755039154396⟩, ⟨false, 89922048088040899⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S10C0.lowPanels =
      [some ⟨⟨1823, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 18134617351017073⟩, ⟨false, 35388426144385771⟩), (⟨false, 17436793017637283⟩, ⟨false, 32697279846034221⟩), (⟨false, 16741345337479506⟩, ⟨false, 30259922298089539⟩), (⟨false, 16056043001385935⟩, ⟨false, 28047292533270233⟩), (⟨false, 15386417281253147⟩, ⟨false, 26034189672465738⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S10C0.lowPanels =
      [some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 1586099781925922⟩, ⟨false, 664392245654740⟩), (⟨false, 1307167751629518⟩, ⟨false, 511190208316896⟩), (⟨false, 1074032728095316⟩, ⟨false, 393580968959989⟩), (⟨false, 880225652992505⟩, ⟨false, 303236664334301⟩), (⟨false, 707972120926370⟩, ⟨false, 233790984489926⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S10C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨369, 512⟩, [⟨false, 782142607121877⟩, ⟨false, 559093377429795⟩, ⟨false, 401847584822625⟩, ⟨false, 290318964718463⟩, ⟨false, 210764412400458⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S10C0.highPanels =
      [some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 11805005735351342⟩, ⟨false, 11147015690464778⟩, ⟨false, 10556231696852608⟩, ⟨false, 10023739424231985⟩, ⟨false, 9542529030964175⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S10C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨691, 500⟩ ⟨174, 125⟩ ⟨880203, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S10C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 5153552565997361⟩, ⟨false, 93599707397752634⟩), (⟨false, 5390795376022314⟩, ⟨false, 92652513327534837⟩), (⟨false, 5617476320807316⟩, ⟨false, 91724178422360552⟩), (⟨false, 5833997240698545⟩, ⟨false, 90814196095057354⟩), (⟨false, 6040755039154396⟩, ⟨false, 89922048088040899⟩)]⟩,
      some ⟨⟨1823, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 18134617351017073⟩, ⟨false, 35388426144385771⟩), (⟨false, 17436793017637283⟩, ⟨false, 32697279846034221⟩), (⟨false, 16741345337479506⟩, ⟨false, 30259922298089539⟩), (⟨false, 16056043001385935⟩, ⟨false, 28047292533270233⟩), (⟨false, 15386417281253147⟩, ⟨false, 26034189672465738⟩)]⟩,
      some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 1586099781925922⟩, ⟨false, 664392245654740⟩), (⟨false, 1307167751629518⟩, ⟨false, 511190208316896⟩), (⟨false, 1074032728095316⟩, ⟨false, 393580968959989⟩), (⟨false, 880225652992505⟩, ⟨false, 303236664334301⟩), (⟨false, 707972120926370⟩, ⟨false, 233790984489926⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨369, 512⟩, [⟨false, 782142607121877⟩, ⟨false, 559093377429795⟩, ⟨false, 401847584822625⟩, ⟨false, 290318964718463⟩, ⟨false, 210764412400458⟩]⟩,
      some ⟨⟨369, 512⟩, ⟨1023, 1024⟩, [⟨false, 11805005735351342⟩, ⟨false, 11147015690464778⟩, ⟨false, 10556231696852608⟩, ⟨false, 10023739424231985⟩, ⟨false, 9542529030964175⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S10C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨691, 500⟩ ⟨174, 125⟩ ⟨880203, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S10C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S10C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S10C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S10C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S10C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S10C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S10C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S10C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S10C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S10C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S10C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨174, 125⟩ prawitzN15To19S10C0.hHi prawitzN15To19S10C0.c ⟨⟨false, 37242781050807528⟩, ⟨false, 37242781050807529⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S10C0.highPanels = []))))))
    prawitzN15To19S10C0_fin

theorem prawitzN15To19Strip10_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip10 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip10_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip10 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip10_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S10C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S10C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S11C0_jsq :
    cellJsquareDI ⟨701, 500⟩ prawitzN15To19S11C0.zetaLo = some ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S11C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S11C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 7819210176130631⟩, ⟨false, 105419502154608435⟩), (⟨false, 8119860070759765⟩, ⟨false, 104021171283307370⟩), (⟨false, 8400758535639067⟩, ⟨false, 102660409492946514⟩), (⟨false, 8662970877899761⟩, ⟨false, 101336119307740433⟩), (⟨false, 8907515431368075⟩, ⟨false, 100046917469549927⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S11C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S11C0.lowPanels =
      [some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 17464950158876255⟩, ⟨false, 26061781941735126⟩), (⟨false, 16444150822897058⟩, ⟨false, 23629261149610919⟩), (⟨false, 15475836943287923⟩, ⟨false, 21468427118744891⟩), (⟨false, 14561630080627374⟩, ⟨false, 19542953555493956⟩), (⟨false, 13700319206802845⟩, ⟨false, 17822179292251856⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S11C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S11C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨6399, 8192⟩, [⟨false, 1613155722195993⟩, ⟨false, 1229726721598506⟩, ⟨false, 943886610939947⟩, ⟨false, 729088951710913⟩, ⟨false, 566476366378797⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S11C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S11C0.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9868850018918203⟩, ⟨false, 9363979616126401⟩, ⟨false, 8900930973853866⟩, ⟨false, 8475436226933921⟩, ⟨false, 8085339659201690⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S11C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨174, 125⟩ ⟨701, 500⟩ ⟨877417, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S11C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2197, 17920⟩, [(⟨false, 7819210176130631⟩, ⟨false, 105419502154608435⟩), (⟨false, 8119860070759765⟩, ⟨false, 104021171283307370⟩), (⟨false, 8400758535639067⟩, ⟨false, 102660409492946514⟩), (⟨false, 8662970877899761⟩, ⟨false, 101336119307740433⟩), (⟨false, 8907515431368075⟩, ⟨false, 100046917469549927⟩)]⟩,
      some ⟨⟨2197, 17920⟩, ⟨3, 10⟩, [(⟨false, 17464950158876255⟩, ⟨false, 26061781941735126⟩), (⟨false, 16444150822897058⟩, ⟨false, 23629261149610919⟩), (⟨false, 15475836943287923⟩, ⟨false, 21468427118744891⟩), (⟨false, 14561630080627374⟩, ⟨false, 19542953555493956⟩), (⟨false, 13700319206802845⟩, ⟨false, 17822179292251856⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨6399, 8192⟩, [⟨false, 1613155722195993⟩, ⟨false, 1229726721598506⟩, ⟨false, 943886610939947⟩, ⟨false, 729088951710913⟩, ⟨false, 566476366378797⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 9868850018918203⟩, ⟨false, 9363979616126401⟩, ⟨false, 8900930973853866⟩, ⟨false, 8475436226933921⟩, ⟨false, 8085339659201690⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S11C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨174, 125⟩ ⟨701, 500⟩ ⟨877417, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S11C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S11C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S11C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S11C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S11C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S11C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S11C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S11C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S11C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S11C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S11C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨701, 500⟩ prawitzN15To19S11C0.hHi prawitzN15To19S11C0.c ⟨⟨false, 38294396922307032⟩, ⟨false, 38294396922307034⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S11C0.highPanels = []))))))
    prawitzN15To19S11C0_fin

theorem prawitzN15To19Strip11_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip11 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip11_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip11 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip11_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S11C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S11C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S12C0_jsq :
    cellJsquareDI ⟨353, 250⟩ prawitzN15To19S12C0.zetaLo = some ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S12C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S12C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 11068587769115381⟩, ⟨false, 114033990082061697⟩), (⟨false, 11396727634760384⟩, ⟨false, 112139173137316538⟩), (⟨false, 11693004164958139⟩, ⟨false, 110310825709946013⟩), (⟨false, 11959808479879488⟩, ⟨false, 108546155163838898⟩), (⟨false, 12199371055841463⟩, ⟨false, 106842183220376634⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S12C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S12C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 14747589611322627⟩, ⟨false, 17456902709629653⟩), (⟨false, 13691674666661277⟩, ⟨false, 15521200328311652⟩), (⟨false, 12700683067776021⟩, ⟨false, 13828227736738870⟩), (⟨false, 11775027350055113⟩, ⟨false, 12343359881572275⟩), (⟨false, 10908958256982924⟩, ⟨false, 11037536771632773⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S12C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S12C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 2723308983620002⟩, ⟨false, 2187643210725717⟩, ⟨false, 1771139698787314⟩, ⟨false, 1444092895077019⟩, ⟨false, 1184970707818170⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S12C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S12C0.highPanels =
      [some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 9453062141254206⟩, ⟨false, 9062212172809727⟩, ⟨false, 8696879148274053⟩, ⟨false, 8355061122714738⟩, ⟨false, 8035533699340598⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S12C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨701, 500⟩ ⟨353, 250⟩ ⟨218661, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S12C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2571, 17920⟩, [(⟨false, 11068587769115381⟩, ⟨false, 114033990082061697⟩), (⟨false, 11396727634760384⟩, ⟨false, 112139173137316538⟩), (⟨false, 11693004164958139⟩, ⟨false, 110310825709946013⟩), (⟨false, 11959808479879488⟩, ⟨false, 108546155163838898⟩), (⟨false, 12199371055841463⟩, ⟨false, 106842183220376634⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨3, 10⟩, [(⟨false, 14747589611322627⟩, ⟨false, 17456902709629653⟩), (⟨false, 13691674666661277⟩, ⟨false, 15521200328311652⟩), (⟨false, 12700683067776021⟩, ⟨false, 13828227736738870⟩), (⟨false, 11775027350055113⟩, ⟨false, 12343359881572275⟩), (⟨false, 10908958256982924⟩, ⟨false, 11037536771632773⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 2723308983620002⟩, ⟨false, 2187643210725717⟩, ⟨false, 1771139698787314⟩, ⟨false, 1444092895077019⟩, ⟨false, 1184970707818170⟩]⟩,
      some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 9453062141254206⟩, ⟨false, 9062212172809727⟩, ⟨false, 8696879148274053⟩, ⟨false, 8355061122714738⟩, ⟨false, 8035533699340598⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S12C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨701, 500⟩ ⟨353, 250⟩ ⟨218661, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S12C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S12C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S12C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S12C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S12C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S12C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S12C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S12C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S12C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S12C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S12C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨353, 250⟩ prawitzN15To19S12C0.hHi prawitzN15To19S12C0.c ⟨⟨false, 39351192480471293⟩, ⟨false, 39351192480471294⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S12C0.highPanels = []))))))
    prawitzN15To19S12C0_fin

theorem prawitzN15To19Strip12_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip12 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip12_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip12 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip12_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S12C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S12C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S13C0_jsq :
    cellJsquareDI ⟨179, 125⟩ prawitzN15To19S13C0.zetaLo = some ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S13C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 1310536046238784⟩, ⟨false, 62198554269543542⟩), (⟨false, 1388387018640983⟩, ⟨false, 61958885057950166⟩), (⟨false, 1465133447689289⟩, ⟨false, 61720903592558252⟩), (⟨false, 1540789537889188⟩, ⟨false, 61484595592366699⟩), (⟨false, 1615369317044594⟩, ⟨false, 61249946908317728⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S13C0.lowPanels =
      [some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 9735417831135384⟩, ⟨false, 51819078484805000⟩), (⟨false, 9976748918923703⟩, ⟨false, 50163111029097921⟩), (⟨false, 10186715051010540⟩, ⟨false, 48571941602694348⟩), (⟨false, 10367745680800634⟩, ⟨false, 47042629030169734⟩), (⟨false, 10522097217770719⟩, ⟨false, 45572395294109900⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S13C0.lowPanels =
      [some ⟨⟨2571, 17920⟩, ⟨4441, 17920⟩, [(⟨false, 12550478786940010⟩, ⟨false, 16331694810830253⟩), (⟨false, 11866598920657549⟩, ⟨false, 14634978747069917⟩), (⟨false, 11191124732302711⟩, ⟨false, 13129223137265873⟩), (⟨false, 10531403690370014⟩, ⟨false, 11791154960180990⟩), (⟨false, 9892709366431938⟩, ⟨false, 10600551512620143⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S13C0.lowPanels =
      [some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 2459117429879420⟩, ⟨false, 1109708254264989⟩), (⟨false, 2063010084724208⟩, ⟨false, 870831223066640⟩), (⟨false, 1725170332726664⟩, ⟨false, 683844020839073⟩), (⟨false, 1429880943642764⟩, ⟨false, 537370408024177⟩), (⟨false, 1183402431315596⟩, ⟨false, 422551549570088⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S13C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨6267, 10240⟩, [⟨false, 614304630533963⟩, ⟨false, 432511467370511⟩, ⟨false, 306010514981053⟩, ⟨false, 217501049353372⟩, ⟨false, 155252485886620⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S13C0.highPanels =
      [some ⟨⟨6267, 10240⟩, ⟨7269, 8192⟩, [⟨false, 6911137742606946⟩, ⟨false, 6231035209534697⟩, ⟨false, 5640173185598779⟩, ⟨false, 5123437187085344⟩, ⟨false, 4668947565550562⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S13C0.highPanels =
      [some ⟨⟨7269, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5680015737815102⟩, ⟨false, 5589203208849338⟩, ⟨false, 5500530257615628⟩, ⟨false, 5413939674151034⟩, ⟨false, 5329375886602146⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S13C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨353, 250⟩ ⟨179, 125⟩ ⟨173827, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S13C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨215, 3584⟩, [(⟨false, 1310536046238784⟩, ⟨false, 62198554269543542⟩), (⟨false, 1388387018640983⟩, ⟨false, 61958885057950166⟩), (⟨false, 1465133447689289⟩, ⟨false, 61720903592558252⟩), (⟨false, 1540789537889188⟩, ⟨false, 61484595592366699⟩), (⟨false, 1615369317044594⟩, ⟨false, 61249946908317728⟩)]⟩,
      some ⟨⟨215, 3584⟩, ⟨2571, 17920⟩, [(⟨false, 9735417831135384⟩, ⟨false, 51819078484805000⟩), (⟨false, 9976748918923703⟩, ⟨false, 50163111029097921⟩), (⟨false, 10186715051010540⟩, ⟨false, 48571941602694348⟩), (⟨false, 10367745680800634⟩, ⟨false, 47042629030169734⟩), (⟨false, 10522097217770719⟩, ⟨false, 45572395294109900⟩)]⟩,
      some ⟨⟨2571, 17920⟩, ⟨4441, 17920⟩, [(⟨false, 12550478786940010⟩, ⟨false, 16331694810830253⟩), (⟨false, 11866598920657549⟩, ⟨false, 14634978747069917⟩), (⟨false, 11191124732302711⟩, ⟨false, 13129223137265873⟩), (⟨false, 10531403690370014⟩, ⟨false, 11791154960180990⟩), (⟨false, 9892709366431938⟩, ⟨false, 10600551512620143⟩)]⟩,
      some ⟨⟨4441, 17920⟩, ⟨3, 10⟩, [(⟨false, 2459117429879420⟩, ⟨false, 1109708254264989⟩), (⟨false, 2063010084724208⟩, ⟨false, 870831223066640⟩), (⟨false, 1725170332726664⟩, ⟨false, 683844020839073⟩), (⟨false, 1429880943642764⟩, ⟨false, 537370408024177⟩), (⟨false, 1183402431315596⟩, ⟨false, 422551549570088⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨6267, 10240⟩, [⟨false, 614304630533963⟩, ⟨false, 432511467370511⟩, ⟨false, 306010514981053⟩, ⟨false, 217501049353372⟩, ⟨false, 155252485886620⟩]⟩,
      some ⟨⟨6267, 10240⟩, ⟨7269, 8192⟩, [⟨false, 6911137742606946⟩, ⟨false, 6231035209534697⟩, ⟨false, 5640173185598779⟩, ⟨false, 5123437187085344⟩, ⟨false, 4668947565550562⟩]⟩,
      some ⟨⟨7269, 8192⟩, ⟨1023, 1024⟩, [⟨false, 5680015737815102⟩, ⟨false, 5589203208849338⟩, ⟨false, 5500530257615628⟩, ⟨false, 5413939674151034⟩, ⟨false, 5329375886602146⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S13C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨353, 250⟩ ⟨179, 125⟩ ⟨173827, 200000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S13C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S13C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S13C0.lowPanels = []))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S13C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨179, 125⟩ prawitzN15To19S13C0.hHi prawitzN15To19S13C0.c ⟨⟨false, 41480461670496652⟩, ⟨false, 41480461670496653⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S13C0.highPanels = []))))))))
    prawitzN15To19S13C0_fin

theorem prawitzN15To19Strip13_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip13 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip13_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip13 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip13_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S13C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S13C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S14C0_jsq :
    cellJsquareDI ⟨363, 250⟩ prawitzN15To19S14C0.zetaLo = some ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S14C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 5218863075554914⟩, ⟨false, 94464009234144823⟩), (⟨false, 5465242830326701⟩, ⟨false, 93556682020803029⟩), (⟨false, 5701394585428122⟩, ⟨false, 92666296131676596⟩), (⟨false, 5927673373294243⟩, ⟨false, 91792592042958268⟩), (⟨false, 6144433550844092⟩, ⟨false, 90935155308867519⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S14C0.lowPanels =
      [some ⟨⟨1823, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 19745968646756560⟩, ⟨false, 38037668979246831⟩), (⟨false, 19074170316725193⟩, ⟨false, 35258644418543464⟩), (⟨false, 18393709982057043⟩, ⟨false, 32732285374803422⟩), (⟨false, 17713997730914009⟩, ⟨false, 30430722521364177⟩), (⟨false, 17042052689650368⟩, ⟨false, 28329640329316614⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S14C0.lowPanels =
      [some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 1996460747637362⟩, ⟨false, 840633043033478⟩), (⟨false, 1673759080495874⟩, ⟨false, 656609761163694⟩), (⟨false, 1398793011595260⟩, ⟨false, 513175282750739⟩), (⟨false, 1165857707799411⟩, ⟨false, 401313492902832⟩), (⟨false, 968625872203809⟩, ⟨false, 314024461781985⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S14C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨355, 512⟩, [⟨false, 949578287054770⟩, ⟨false, 680686892785221⟩, ⟨false, 490398196285152⟩, ⟨false, 355019130451821⟩, ⟨false, 258212161368826⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S14C0.highPanels =
      [some ⟨⟨355, 512⟩, ⟨1023, 1024⟩, [⟨false, 11834093944090717⟩, ⟨false, 11120724052626615⟩, ⟨false, 10485250190672254⟩, ⟨false, 9916481303185432⟩, ⟨false, 9405106928365259⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S14C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨179, 125⟩ ⟨363, 250⟩ ⟨863677, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S14C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1823, 17920⟩, [(⟨false, 5218863075554914⟩, ⟨false, 94464009234144823⟩), (⟨false, 5465242830326701⟩, ⟨false, 93556682020803029⟩), (⟨false, 5701394585428122⟩, ⟨false, 92666296131676596⟩), (⟨false, 5927673373294243⟩, ⟨false, 91792592042958268⟩), (⟨false, 6144433550844092⟩, ⟨false, 90935155308867519⟩)]⟩,
      some ⟨⟨1823, 17920⟩, ⟨1157, 4480⟩, [(⟨false, 19745968646756560⟩, ⟨false, 38037668979246831⟩), (⟨false, 19074170316725193⟩, ⟨false, 35258644418543464⟩), (⟨false, 18393709982057043⟩, ⟨false, 32732285374803422⟩), (⟨false, 17713997730914009⟩, ⟨false, 30430722521364177⟩), (⟨false, 17042052689650368⟩, ⟨false, 28329640329316614⟩)]⟩,
      some ⟨⟨1157, 4480⟩, ⟨3, 10⟩, [(⟨false, 1996460747637362⟩, ⟨false, 840633043033478⟩), (⟨false, 1673759080495874⟩, ⟨false, 656609761163694⟩), (⟨false, 1398793011595260⟩, ⟨false, 513175282750739⟩), (⟨false, 1165857707799411⟩, ⟨false, 401313492902832⟩), (⟨false, 968625872203809⟩, ⟨false, 314024461781985⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨355, 512⟩, [⟨false, 949578287054770⟩, ⟨false, 680686892785221⟩, ⟨false, 490398196285152⟩, ⟨false, 355019130451821⟩, ⟨false, 258212161368826⟩]⟩,
      some ⟨⟨355, 512⟩, ⟨1023, 1024⟩, [⟨false, 11834093944090717⟩, ⟨false, 11120724052626615⟩, ⟨false, 10485250190672254⟩, ⟨false, 9916481303185432⟩, ⟨false, 9405106928365259⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S14C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨179, 125⟩ ⟨363, 250⟩ ⟨863677, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S14C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S14C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S14C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S14C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S14C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S14C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S14C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S14C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨363, 250⟩ prawitzN15To19S14C0.hHi prawitzN15To19S14C0.c ⟨⟨false, 43630586230076685⟩, ⟨false, 43630586230076687⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S14C0.highPanels = []))))))
    prawitzN15To19S14C0_fin

theorem prawitzN15To19Strip14_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip14 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip14_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip14 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip14_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S14C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S14C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S15C0_jsq :
    cellJsquareDI ⟨184, 125⟩ prawitzN15To19S15C0.zetaLo = some ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S15C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S15C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨149, 1120⟩, [(⟨false, 9619715944824768⟩, ⟨false, 111592707894974776⟩), (⟨false, 9965916946324125⟩, ⟨false, 109999382881140899⟩), (⟨false, 10286657209656648⟩, ⟨false, 108452728159528583⟩), (⟨false, 10583466355224719⟩, ⟨false, 106951045742757540⟩), (⟨false, 10857777427318830⟩, ⟨false, 105492873385116538⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S15C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S15C0.lowPanels =
      [some ⟨⟨149, 1120⟩, ⟨3, 10⟩, [(⟨false, 18198019698332199⟩, ⟨false, 23682356216599870⟩), (⟨false, 17115830128167100⟩, ⟨false, 21366620368326248⟩), (⟨false, 16082700843574600⟩, ⟨false, 19314970700143090⟩), (⟨false, 15102324196249273⟩, ⟨false, 17492229735049894⟩), (⟨false, 14176119796188379⟩, ⟨false, 15868586935257641⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S15C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S15C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨6399, 8192⟩, [⟨false, 2219676556166633⟩, ⟨false, 1710695517779099⟩, ⟨false, 1327513679294264⟩, ⟨false, 1036829603436880⟩, ⟨false, 814708497961262⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S15C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S15C0.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 10118778885875340⟩, ⟨false, 9603063177166437⟩, ⟨false, 9128943111868847⟩, ⟨false, 8692318010023303⟩, ⟨false, 8289767514440750⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S15C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨363, 250⟩ ⟨184, 125⟩ ⟨858269, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S15C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨149, 1120⟩, [(⟨false, 9619715944824768⟩, ⟨false, 111592707894974776⟩), (⟨false, 9965916946324125⟩, ⟨false, 109999382881140899⟩), (⟨false, 10286657209656648⟩, ⟨false, 108452728159528583⟩), (⟨false, 10583466355224719⟩, ⟨false, 106951045742757540⟩), (⟨false, 10857777427318830⟩, ⟨false, 105492873385116538⟩)]⟩,
      some ⟨⟨149, 1120⟩, ⟨3, 10⟩, [(⟨false, 18198019698332199⟩, ⟨false, 23682356216599870⟩), (⟨false, 17115830128167100⟩, ⟨false, 21366620368326248⟩), (⟨false, 16082700843574600⟩, ⟨false, 19314970700143090⟩), (⟨false, 15102324196249273⟩, ⟨false, 17492229735049894⟩), (⟨false, 14176119796188379⟩, ⟨false, 15868586935257641⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨6399, 8192⟩, [⟨false, 2219676556166633⟩, ⟨false, 1710695517779099⟩, ⟨false, 1327513679294264⟩, ⟨false, 1036829603436880⟩, ⟨false, 814708497961262⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 10118778885875340⟩, ⟨false, 9603063177166437⟩, ⟨false, 9128943111868847⟩, ⟨false, 8692318010023303⟩, ⟨false, 8289767514440750⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S15C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨363, 250⟩ ⟨184, 125⟩ ⟨858269, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S15C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S15C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S15C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S15C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S15C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S15C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S15C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨184, 125⟩ prawitzN15To19S15C0.hHi prawitzN15To19S15C0.c ⟨⟨false, 45801674619885607⟩, ⟨false, 45801674619885609⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S15C0.highPanels = []))))))
    prawitzN15To19S15C0_fin

theorem prawitzN15To19Strip15_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip15 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip15_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip15 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip15_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S15C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S15C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S16C0_jsq :
    cellJsquareDI ⟨373, 250⟩ prawitzN15To19S16C0.zetaLo = some ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S16C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S16C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 13306581420510734⟩, ⟨false, 119442386579694332⟩), (⟨false, 13671591221296871⟩, ⟨false, 117356200262623581⟩), (⟨false, 13997604441495148⟩, ⟨false, 115347917227524571⟩), (⟨false, 14287787783673809⟩, ⟨false, 113413847443073096⟩), (⟨false, 14545058784217515⟩, ⟨false, 111550664450418084⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S16C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S16C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 15487628655450842⟩, ⟨false, 15844765496305555⟩), (⟨false, 14373320093332200⟩, ⟨false, 14022531676729342⟩), (⟨false, 13321586228260741⟩, ⟨false, 12433090063621941⟩), (⟨false, 12334779234523617⟩, ⟨false, 11043256928611762⟩), (⟨false, 11413040090740999⟩, ⟨false, 9825088358555080⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S16C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S16C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 3785366966218267⟩, ⟨false, 3066987409037282⟩, ⟨false, 2504236874237382⟩, ⟨false, 2059212308591926⟩, ⟨false, 1704158916643264⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S16C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S16C0.highPanels =
      [some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 9994558453490977⟩, ⟨false, 9604137677223648⟩, ⟨false, 9237632623953144⟩, ⟨false, 8893294430708580⟩, ⟨false, 8569514168767839⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S16C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨184, 125⟩ ⟨373, 250⟩ ⟨85291, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S16C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨197, 1280⟩, [(⟨false, 13306581420510734⟩, ⟨false, 119442386579694332⟩), (⟨false, 13671591221296871⟩, ⟨false, 117356200262623581⟩), (⟨false, 13997604441495148⟩, ⟨false, 115347917227524571⟩), (⟨false, 14287787783673809⟩, ⟨false, 113413847443073096⟩), (⟨false, 14545058784217515⟩, ⟨false, 111550664450418084⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨3, 10⟩, [(⟨false, 15487628655450842⟩, ⟨false, 15844765496305555⟩), (⟨false, 14373320093332200⟩, ⟨false, 14022531676729342⟩), (⟨false, 13321586228260741⟩, ⟨false, 12433090063621941⟩), (⟨false, 12334779234523617⟩, ⟨false, 11043256928611762⟩), (⟨false, 11413040090740999⟩, ⟨false, 9825088358555080⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3327, 4096⟩, [⟨false, 3785366966218267⟩, ⟨false, 3066987409037282⟩, ⟨false, 2504236874237382⟩, ⟨false, 2059212308591926⟩, ⟨false, 1704158916643264⟩]⟩,
      some ⟨⟨3327, 4096⟩, ⟨1023, 1024⟩, [⟨false, 9994558453490977⟩, ⟨false, 9604137677223648⟩, ⟨false, 9237632623953144⟩, ⟨false, 8893294430708580⟩, ⟨false, 8569514168767839⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S16C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨184, 125⟩ ⟨373, 250⟩ ⟨85291, 100000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S16C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S16C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S16C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S16C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S16C0.lowPanels = []))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S16C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S16C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨373, 250⟩ prawitzN15To19S16C0.hHi prawitzN15To19S16C0.c ⟨⟨false, 47993833428189056⟩, ⟨false, 47993833428189057⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S16C0.highPanels = []))))))
    prawitzN15To19S16C0_fin

theorem prawitzN15To19Strip16_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip16 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip16_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip16 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip16_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S16C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S16C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
