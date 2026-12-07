module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN15To19

/-!
# Kernel Verification Slice `PrawitzN15To19Checks00` for n = 15..19 on [33/25, 19/10]

Verifies strips `prawitzN15To19Strip00` through `prawitzN15To19Strip06` (`7` cells,
`673` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN15To19S00C0_jsq :
    cellJsquareDI ⟨331, 250⟩ prawitzN15To19S00C0.zetaLo = some ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S00C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11981, 307200⟩, [(⟨false, 379369057373701⟩, ⟨false, 41777755823389084⟩), (⟨false, 403407175993466⟩, ⟨false, 41700068857504688⟩), (⟨false, 427293919767861⟩, ⟨false, 41622639382972660⟩), (⟨false, 451030194363843⟩, ⟨false, 41545466379587877⟩), (⟨false, 474616900193103⟩, ⟨false, 41468548831550148⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S00C0.lowPanels =
      [some ⟨⟨11981, 307200⟩, ⟨27659, 307200⟩, [(⟨false, 3190829506981753⟩, ⟨false, 43581409683510734⟩), (⟨false, 3341369119887574⟩, ⟨false, 42918021008719545⟩), (⟨false, 3485506146232654⟩, ⟨false, 42266750786793960⟩), (⟨false, 3623448509902971⟩, ⟨false, 41627348767276652⟩), (⟨false, 3755400198463163⟩, ⟨false, 40999570531411180⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S00C0.lowPanels =
      [some ⟨⟨27659, 307200⟩, ⟨43337, 307200⟩, [(⟨false, 6209327242909440⟩, ⟨false, 25208420693644879⟩), (⟨false, 6296265048270046⟩, ⟨false, 24036450683309088⟩), (⟨false, 6360457874410405⟩, ⟨false, 22922406312158450⟩), (⟨false, 6404055049813722⟩, ⟨false, 21863259512004011⟩), (⟨false, 6429035541322279⟩, ⟨false, 20856148357662947⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S00C0.lowPanels =
      [some ⟨⟨43337, 307200⟩, ⟨11723, 51200⟩, [(⟨false, 9492012212133895⟩, ⟨false, 14025475653524262⟩), (⟨false, 8973197785255908⟩, ⟨false, 12548622520622977⟩), (⟨false, 8458762532457952⟩, ⟨false, 11237601560748324⟩), (⟨false, 7954712840288791⟩, ⟨false, 10072563623798040⟩), (⟨false, 7465445247500268⟩, ⟨false, 9036180290297897⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_low4 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S00C0.lowPanels =
      [some ⟨⟨11723, 51200⟩, ⟨7, 25⟩, [(⟨false, 2332647368673628⟩, ⟨false, 1361673841978579⟩), (⟨false, 1975011366268230⟩, ⟨false, 1083399437761066⟩), (⟨false, 1666876815525975⟩, ⟨false, 862569553229811⟩), (⟨false, 1402948412462409⟩, ⟨false, 687203001911272⟩), (⟨false, 1177994608983933⟩, ⟨false, 547843673221518⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S00C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨6971, 12800⟩, [⟨false, 515645229878311⟩, ⟨false, 365207093704416⟩, ⟨false, 259639363281760⟩, ⟨false, 185207698551006⟩, ⟨false, 132509367520794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S00C0.highPanels =
      [some ⟨⟨6971, 12800⟩, ⟨6269, 8192⟩, [⟨false, 600885768485944⟩, ⟨false, 461954379177249⟩, ⟨false, 356724050701018⟩, ⟨false, 276549195161328⟩, ⟨false, 215145244989062⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S00C0.highPanels =
      [some ⟨⟨6269, 8192⟩, ⟨3697, 4096⟩, [⟨false, 6269379221129869⟩, ⟨false, 5780298858464915⟩, ⟨false, 5338155064384972⟩, ⟨false, 4937661424082029⟩, ⟨false, 4574196614757863⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_high3 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S00C0.highPanels =
      [some ⟨⟨3697, 4096⟩, ⟨1023, 1024⟩, [⟨false, 4452090985630167⟩, ⟨false, 4393725471782730⟩, ⟨false, 4336504258402201⟩, ⟨false, 4280402010000387⟩, ⟨false, 4225393992789619⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S00C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨33, 25⟩ ⟨331, 250⟩ ⟨899487, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S00C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨11981, 307200⟩, [(⟨false, 379369057373701⟩, ⟨false, 41777755823389084⟩), (⟨false, 403407175993466⟩, ⟨false, 41700068857504688⟩), (⟨false, 427293919767861⟩, ⟨false, 41622639382972660⟩), (⟨false, 451030194363843⟩, ⟨false, 41545466379587877⟩), (⟨false, 474616900193103⟩, ⟨false, 41468548831550148⟩)]⟩,
      some ⟨⟨11981, 307200⟩, ⟨27659, 307200⟩, [(⟨false, 3190829506981753⟩, ⟨false, 43581409683510734⟩), (⟨false, 3341369119887574⟩, ⟨false, 42918021008719545⟩), (⟨false, 3485506146232654⟩, ⟨false, 42266750786793960⟩), (⟨false, 3623448509902971⟩, ⟨false, 41627348767276652⟩), (⟨false, 3755400198463163⟩, ⟨false, 40999570531411180⟩)]⟩,
      some ⟨⟨27659, 307200⟩, ⟨43337, 307200⟩, [(⟨false, 6209327242909440⟩, ⟨false, 25208420693644879⟩), (⟨false, 6296265048270046⟩, ⟨false, 24036450683309088⟩), (⟨false, 6360457874410405⟩, ⟨false, 22922406312158450⟩), (⟨false, 6404055049813722⟩, ⟨false, 21863259512004011⟩), (⟨false, 6429035541322279⟩, ⟨false, 20856148357662947⟩)]⟩,
      some ⟨⟨43337, 307200⟩, ⟨11723, 51200⟩, [(⟨false, 9492012212133895⟩, ⟨false, 14025475653524262⟩), (⟨false, 8973197785255908⟩, ⟨false, 12548622520622977⟩), (⟨false, 8458762532457952⟩, ⟨false, 11237601560748324⟩), (⟨false, 7954712840288791⟩, ⟨false, 10072563623798040⟩), (⟨false, 7465445247500268⟩, ⟨false, 9036180290297897⟩)]⟩,
      some ⟨⟨11723, 51200⟩, ⟨7, 25⟩, [(⟨false, 2332647368673628⟩, ⟨false, 1361673841978579⟩), (⟨false, 1975011366268230⟩, ⟨false, 1083399437761066⟩), (⟨false, 1666876815525975⟩, ⟨false, 862569553229811⟩), (⟨false, 1402948412462409⟩, ⟨false, 687203001911272⟩), (⟨false, 1177994608983933⟩, ⟨false, 547843673221518⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨6971, 12800⟩, [⟨false, 515645229878311⟩, ⟨false, 365207093704416⟩, ⟨false, 259639363281760⟩, ⟨false, 185207698551006⟩, ⟨false, 132509367520794⟩]⟩,
      some ⟨⟨6971, 12800⟩, ⟨6269, 8192⟩, [⟨false, 600885768485944⟩, ⟨false, 461954379177249⟩, ⟨false, 356724050701018⟩, ⟨false, 276549195161328⟩, ⟨false, 215145244989062⟩]⟩,
      some ⟨⟨6269, 8192⟩, ⟨3697, 4096⟩, [⟨false, 6269379221129869⟩, ⟨false, 5780298858464915⟩, ⟨false, 5338155064384972⟩, ⟨false, 4937661424082029⟩, ⟨false, 4574196614757863⟩]⟩,
      some ⟨⟨3697, 4096⟩, ⟨1023, 1024⟩, [⟨false, 4452090985630167⟩, ⟨false, 4393725471782730⟩, ⟨false, 4336504258402201⟩, ⟨false, 4280402010000387⟩, ⟨false, 4225393992789619⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S00C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨33, 25⟩ ⟨331, 250⟩ ⟨899487, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S00C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S00C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_low3)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S00C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_low4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN15To19S00C0.lowPanels = []))))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_high2)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S00C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S00C0_high3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨331, 250⟩ prawitzN15To19S00C0.hHi prawitzN15To19S00C0.c ⟨⟨false, 30228933695341684⟩, ⟨false, 30228933695341685⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S00C0.highPanels = []))))))))))
    prawitzN15To19S00C0_fin

theorem prawitzN15To19Strip00_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip00 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip00_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip00 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip00_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S00C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S00C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S01C0_jsq :
    cellJsquareDI ⟨166, 125⟩ prawitzN15To19S01C0.zetaLo = some ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S01C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9239, 179200⟩, [(⟨false, 830261541980734⟩, ⟨false, 54122244714808425⟩), (⟨false, 880747510994494⟩, ⟨false, 53951123339731301⟩), (⟨false, 930660763591102⟩, ⟨false, 53780981117284611⟩), (⟨false, 980007262535810⟩, ⟨false, 53611811334178899⟩), (⟨false, 1028792910444337⟩, ⟨false, 53443607327314942⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S01C0.lowPanels =
      [some ⟨⟨9239, 179200⟩, ⟨697, 5600⟩, [(⟨false, 6834632296538913⟩, ⟨false, 50130341301719727⟩), (⟨false, 7049000132948799⟩, ⟨false, 48785573486854679⟩), (⟨false, 7242974929163726⟩, ⟨false, 47485045962054938⟩), (⟨false, 7417848582056777⟩, ⟨false, 46227070892375712⟩), (⟨false, 7574838092930716⟩, ⟨false, 45010038037599689⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S01C0.lowPanels =
      [some ⟨⟨697, 5600⟩, ⟨899, 3584⟩, [(⟨false, 13060810729667787⟩, ⟨false, 21172233626031338⟩), (⟨false, 12366552311745251⟩, ⟨false, 19141072292062798⟩), (⟨false, 11687694476140999⟩, ⟨false, 17330801088784262⟩), (⟨false, 11030079846834912⟩, ⟨false, 15714247736568090⟩), (⟨false, 10397609805048840⟩, ⟨false, 14267960320682720⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S01C0.lowPanels =
      [some ⟨⟨899, 3584⟩, ⟨7, 25⟩, [(⟨false, 1081611226433350⟩, ⟨false, 534781677246886⟩), (⟨false, 893326867910621⟩, ⟨false, 413816046951451⟩), (⟨false, 735154732098022⟩, ⟨false, 320300792684148⟩), (⟨false, 603074666012123⟩, ⟨false, 247986683156393⟩), (⟨false, 493344871179844⟩, ⟨false, 192051686487724⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S01C0.highPanels =
      [some ⟨⟨7, 25⟩, ⟨47189, 81920⟩, [⟨false, 530586233830259⟩, ⟨false, 375950181517334⟩, ⟨false, 267460404105458⟩, ⟨false, 190956048297212⟩, ⟨false, 136764259781286⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S01C0.highPanels =
      [some ⟨⟨47189, 81920⟩, ⟨415, 512⟩, [⟨false, 1752235015666166⟩, ⟨false, 1451036175073799⟩, ⟨false, 1206563989641560⟩, ⟨false, 1006956903736177⟩, ⟨false, 843123448102455⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S01C0.highPanels =
      [some ⟨⟨415, 512⟩, ⟨1023, 1024⟩, [⟨false, 9834920811817006⟩, ⟨false, 9441642529891501⟩, ⟨false, 9073713856342487⟩, ⟨false, 8729367161416319⟩, ⟨false, 8406593466093446⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S01C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨331, 250⟩ ⟨166, 125⟩ ⟨28073, 31250⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S01C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨9239, 179200⟩, [(⟨false, 830261541980734⟩, ⟨false, 54122244714808425⟩), (⟨false, 880747510994494⟩, ⟨false, 53951123339731301⟩), (⟨false, 930660763591102⟩, ⟨false, 53780981117284611⟩), (⟨false, 980007262535810⟩, ⟨false, 53611811334178899⟩), (⟨false, 1028792910444337⟩, ⟨false, 53443607327314942⟩)]⟩,
      some ⟨⟨9239, 179200⟩, ⟨697, 5600⟩, [(⟨false, 6834632296538913⟩, ⟨false, 50130341301719727⟩), (⟨false, 7049000132948799⟩, ⟨false, 48785573486854679⟩), (⟨false, 7242974929163726⟩, ⟨false, 47485045962054938⟩), (⟨false, 7417848582056777⟩, ⟨false, 46227070892375712⟩), (⟨false, 7574838092930716⟩, ⟨false, 45010038037599689⟩)]⟩,
      some ⟨⟨697, 5600⟩, ⟨899, 3584⟩, [(⟨false, 13060810729667787⟩, ⟨false, 21172233626031338⟩), (⟨false, 12366552311745251⟩, ⟨false, 19141072292062798⟩), (⟨false, 11687694476140999⟩, ⟨false, 17330801088784262⟩), (⟨false, 11030079846834912⟩, ⟨false, 15714247736568090⟩), (⟨false, 10397609805048840⟩, ⟨false, 14267960320682720⟩)]⟩,
      some ⟨⟨899, 3584⟩, ⟨7, 25⟩, [(⟨false, 1081611226433350⟩, ⟨false, 534781677246886⟩), (⟨false, 893326867910621⟩, ⟨false, 413816046951451⟩), (⟨false, 735154732098022⟩, ⟨false, 320300792684148⟩), (⟨false, 603074666012123⟩, ⟨false, 247986683156393⟩), (⟨false, 493344871179844⟩, ⟨false, 192051686487724⟩)]⟩]
      [some ⟨⟨7, 25⟩, ⟨47189, 81920⟩, [⟨false, 530586233830259⟩, ⟨false, 375950181517334⟩, ⟨false, 267460404105458⟩, ⟨false, 190956048297212⟩, ⟨false, 136764259781286⟩]⟩,
      some ⟨⟨47189, 81920⟩, ⟨415, 512⟩, [⟨false, 1752235015666166⟩, ⟨false, 1451036175073799⟩, ⟨false, 1206563989641560⟩, ⟨false, 1006956903736177⟩, ⟨false, 843123448102455⟩]⟩,
      some ⟨⟨415, 512⟩, ⟨1023, 1024⟩, [⟨false, 9834920811817006⟩, ⟨false, 9441642529891501⟩, ⟨false, 9073713856342487⟩, ⟨false, 8729367161416319⟩, ⟨false, 8406593466093446⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S01C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨331, 250⟩ ⟨166, 125⟩ ⟨28073, 31250⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S01C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S01C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S01C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S01C0.lowPanels = []))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S01C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S01C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨166, 125⟩ prawitzN15To19S01C0.hHi prawitzN15To19S01C0.c ⟨⟨false, 30634931617218654⟩, ⟨false, 30634931617218655⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S01C0.highPanels = []))))))))
    prawitzN15To19S01C0_fin

theorem prawitzN15To19Strip01_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip01 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip01_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip01 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip01_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S01C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S01C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S02C0_jsq :
    cellJsquareDI ⟨333, 250⟩ prawitzN15To19S02C0.zetaLo = some ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S02C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1963, 35840⟩, [(⟨false, 949040670339607⟩, ⟨false, 57215930862133285⟩), (⟨false, 1006215012692882⟩, ⟨false, 57018913805814530⟩), (⟨false, 1062675958427604⟩, ⟨false, 56823128894497208⟩), (⟨false, 1118431641567332⟩, ⟨false, 56628566887381711⟩), (⟨false, 1173490106314655⟩, ⟨false, 56435218619264336⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S02C0.lowPanels =
      [some ⟨⟨1963, 35840⟩, ⟨149, 1120⟩, [(⟨false, 7658208401662638⟩, ⟨false, 51276056685854321⟩), (⟨false, 7872379207464053⟩, ⟨false, 49775518419329547⟩), (⟨false, 8062690076142058⟩, ⟨false, 48329006357432713⟩), (⟨false, 8230826514277164⟩, ⟨false, 46934276614817571⟩), (⟨false, 8378365914998018⟩, ⟨false, 45589160340758541⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S02C0.lowPanels =
      [some ⟨⟨149, 1120⟩, ⟨963, 3584⟩, [(⟨false, 12875451312318993⟩, ⟨false, 19004035838874113⟩), (⟨false, 12074751863589330⟩, ⟨false, 17040010418680542⟩), (⟨false, 11307271045849630⟩, ⟨false, 15305082313278867⟩), (⟨false, 10576865447528456⟩, ⟨false, 13769052124997770⟩), (⟨false, 9885514070317190⟩, ⟨false, 12406161287069881⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S02C0.lowPanels =
      [some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 856232794460813⟩, ⟨false, 363729265906114⟩), (⟨false, 687317604073815⟩, ⟨false, 273487836568470⟩), (⟨false, 549773587245433⟩, ⟨false, 205705866304841⟩), (⟨false, 433650658191524⟩, ⟨false, 154776086427763⟩), (⟨false, 340806519037805⟩, ⟨false, 116495503402894⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S02C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3171, 5120⟩, [⟨false, 323026769239252⟩, ⟨false, 221195085655420⟩, ⟨false, 152219660117042⟩, ⟨false, 105222604865206⟩, ⟨false, 73029380262351⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S02C0.highPanels =
      [some ⟨⟨3171, 5120⟩, ⟨14583, 16384⟩, [⟨false, 5108958971426111⟩, ⟨false, 4561334280195641⟩, ⟨false, 4088903207709108⟩, ⟨false, 3678579469330269⟩, ⟨false, 3320059298094130⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S02C0.highPanels =
      [some ⟨⟨14583, 16384⟩, ⟨1023, 1024⟩, [⟨false, 4947510547695541⟩, ⟨false, 4841864822751285⟩, ⟨false, 4739322967099562⟩, ⟨false, 4639781281711253⟩, ⟨false, 4543139778242141⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S02C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨166, 125⟩ ⟨333, 250⟩ ⟨897187, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S02C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1963, 35840⟩, [(⟨false, 949040670339607⟩, ⟨false, 57215930862133285⟩), (⟨false, 1006215012692882⟩, ⟨false, 57018913805814530⟩), (⟨false, 1062675958427604⟩, ⟨false, 56823128894497208⟩), (⟨false, 1118431641567332⟩, ⟨false, 56628566887381711⟩), (⟨false, 1173490106314655⟩, ⟨false, 56435218619264336⟩)]⟩,
      some ⟨⟨1963, 35840⟩, ⟨149, 1120⟩, [(⟨false, 7658208401662638⟩, ⟨false, 51276056685854321⟩), (⟨false, 7872379207464053⟩, ⟨false, 49775518419329547⟩), (⟨false, 8062690076142058⟩, ⟨false, 48329006357432713⟩), (⟨false, 8230826514277164⟩, ⟨false, 46934276614817571⟩), (⟨false, 8378365914998018⟩, ⟨false, 45589160340758541⟩)]⟩,
      some ⟨⟨149, 1120⟩, ⟨963, 3584⟩, [(⟨false, 12875451312318993⟩, ⟨false, 19004035838874113⟩), (⟨false, 12074751863589330⟩, ⟨false, 17040010418680542⟩), (⟨false, 11307271045849630⟩, ⟨false, 15305082313278867⟩), (⟨false, 10576865447528456⟩, ⟨false, 13769052124997770⟩), (⟨false, 9885514070317190⟩, ⟨false, 12406161287069881⟩)]⟩,
      some ⟨⟨963, 3584⟩, ⟨3, 10⟩, [(⟨false, 856232794460813⟩, ⟨false, 363729265906114⟩), (⟨false, 687317604073815⟩, ⟨false, 273487836568470⟩), (⟨false, 549773587245433⟩, ⟨false, 205705866304841⟩), (⟨false, 433650658191524⟩, ⟨false, 154776086427763⟩), (⟨false, 340806519037805⟩, ⟨false, 116495503402894⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3171, 5120⟩, [⟨false, 323026769239252⟩, ⟨false, 221195085655420⟩, ⟨false, 152219660117042⟩, ⟨false, 105222604865206⟩, ⟨false, 73029380262351⟩]⟩,
      some ⟨⟨3171, 5120⟩, ⟨14583, 16384⟩, [⟨false, 5108958971426111⟩, ⟨false, 4561334280195641⟩, ⟨false, 4088903207709108⟩, ⟨false, 3678579469330269⟩, ⟨false, 3320059298094130⟩]⟩,
      some ⟨⟨14583, 16384⟩, ⟨1023, 1024⟩, [⟨false, 4947510547695541⟩, ⟨false, 4841864822751285⟩, ⟨false, 4739322967099562⟩, ⟨false, 4639781281711253⟩, ⟨false, 4543139778242141⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S02C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨166, 125⟩ ⟨333, 250⟩ ⟨897187, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S02C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S02C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S02C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_low3)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 4 prawitzN15To19S02C0.lowPanels = []))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S02C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S02C0_high2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨333, 250⟩ prawitzN15To19S02C0.hHi prawitzN15To19S02C0.c ⟨⟨false, 31041754571453703⟩, ⟨false, 31041754571453705⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S02C0.highPanels = []))))))))
    prawitzN15To19S02C0_fin

theorem prawitzN15To19Strip02_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip02 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip02_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip02 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip02_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S02C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S02C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S03C0_jsq :
    cellJsquareDI ⟨669, 500⟩ prawitzN15To19S03C0.zetaLo = some ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨283, 12288⟩, [(⟨false, 94806049870122⟩, ⟨false, 24877704825309631⟩), (⟨false, 101036189796981⟩, ⟨false, 24861440910574060⟩), (⟨false, 107255175282802⟩, ⟨false, 24845195426538791⟩), (⟨false, 113463028799921⟩, ⟨false, 24828968348317070⟩), (⟨false, 119659772776301⟩, ⟨false, 24812759651058733⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨283, 12288⟩, ⟨1469, 20480⟩, [(⟨false, 1859639715620134⟩, ⟨false, 47124173614474444⟩), (⟨false, 1961883235451320⟩, ⟨false, 46732385167710661⟩), (⟨false, 2061706131175676⟩, ⟨false, 46344892145381174⟩), (⟨false, 2159156241632115⟩, ⟨false, 45961639386738323⟩), (⟨false, 2254280499632125⟩, ⟨false, 45582572505122096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨1469, 20480⟩, ⟨14611, 122880⟩, [(⟨false, 4859767371392741⟩, ⟨false, 30369046973743958⟩), (⟨false, 5008759407251517⟩, ⟨false, 29417336732233068⟩), (⟨false, 5142584558000493⟩, ⟨false, 28497836840306049⟩), (⟨false, 5262156028508499⟩, ⟨false, 27609382550320532⟩), (⟨false, 5368338266351932⟩, ⟨false, 26750850714120713⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low3 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨14611, 122880⟩, ⟨197, 1280⟩, [(⟨false, 4637159946560545⟩, ⟨false, 13020034325439039⟩), (⟨false, 4627865618500019⟩, ⟨false, 12193509470437213⟩), (⟨false, 4600986908247724⟩, ⟨false, 11420539338341647⟩), (⟨false, 4558870372552144⟩, ⟨false, 10697583692050218⟩), (⟨false, 4503625862652991⟩, ⟨false, 10021340835990428⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low4 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨197, 1280⟩, ⟨2511, 10240⟩, [(⟨false, 9092988052651288⟩, ⟨false, 11489167739972626⟩), (⟨false, 8478927362633328⟩, ⟨false, 10141172385886629⟩), (⟨false, 7885307625426949⟩, ⟨false, 8960743623528265⟩), (⟨false, 7316855357630555⟩, ⟨false, 7925797048060816⟩), (⟨false, 6776586754430207⟩, ⟨false, 7017324940230689⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_low5 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 5 prawitzN15To19S03C0.lowPanels =
      [some ⟨⟨2511, 10240⟩, ⟨3, 10⟩, [(⟨false, 1960206850410703⟩, ⟨false, 972864033618999⟩), (⟨false, 1619311516746630⟩, ⟨false, 755129882740902⟩), (⟨false, 1331691592308149⟩, ⟨false, 586597392818136⟩), (⟨false, 1089910355300685⟩, ⟨false, 456037937189967⟩), (⟨false, 888601527073195⟩, ⟨false, 354811319112028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S03C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨42783, 81920⟩, [⟨false, 304239892316830⟩, ⟨false, 208609631365408⟩, ⟨false, 143581021552160⟩, ⟨false, 99160386926322⟩, ⟨false, 68692920624748⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S03C0.highPanels =
      [some ⟨⟨42783, 81920⟩, ⟨2901, 4096⟩, [⟨false, 119756172473427⟩, ⟨false, 81429019289971⟩, ⟨false, 55641631772322⟩, ⟨false, 38192205051204⟩, ⟨false, 26322696619990⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_high2 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S03C0.highPanels =
      [some ⟨⟨2901, 4096⟩, ⟨27891, 32768⟩, [⟨false, 2984868405568447⟩, ⟨false, 2591333922522313⟩, ⟨false, 2255425000959128⟩, ⟨false, 1967778733382088⟩, ⟨false, 1720701786939491⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_high3 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S03C0.highPanels =
      [some ⟨⟨27891, 32768⟩, ⟨7929, 8192⟩, [⟨false, 6719022072097563⟩, ⟨false, 6480733656486194⟩, ⟨false, 6253869371561119⟩, ⟨false, 6037789776040122⟩, ⟨false, 5831894803371681⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_high4 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S03C0.highPanels =
      [some ⟨⟨7929, 8192⟩, ⟨1023, 1024⟩, [⟨false, 581907881590139⟩, ⟨false, 581130345021943⟩, ⟨false, 580353847386426⟩, ⟨false, 579578387295384⟩, ⟨false, 578803963362463⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S03C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨333, 250⟩ ⟨669, 500⟩ ⟨223867, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S03C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨283, 12288⟩, [(⟨false, 94806049870122⟩, ⟨false, 24877704825309631⟩), (⟨false, 101036189796981⟩, ⟨false, 24861440910574060⟩), (⟨false, 107255175282802⟩, ⟨false, 24845195426538791⟩), (⟨false, 113463028799921⟩, ⟨false, 24828968348317070⟩), (⟨false, 119659772776301⟩, ⟨false, 24812759651058733⟩)]⟩,
      some ⟨⟨283, 12288⟩, ⟨1469, 20480⟩, [(⟨false, 1859639715620134⟩, ⟨false, 47124173614474444⟩), (⟨false, 1961883235451320⟩, ⟨false, 46732385167710661⟩), (⟨false, 2061706131175676⟩, ⟨false, 46344892145381174⟩), (⟨false, 2159156241632115⟩, ⟨false, 45961639386738323⟩), (⟨false, 2254280499632125⟩, ⟨false, 45582572505122096⟩)]⟩,
      some ⟨⟨1469, 20480⟩, ⟨14611, 122880⟩, [(⟨false, 4859767371392741⟩, ⟨false, 30369046973743958⟩), (⟨false, 5008759407251517⟩, ⟨false, 29417336732233068⟩), (⟨false, 5142584558000493⟩, ⟨false, 28497836840306049⟩), (⟨false, 5262156028508499⟩, ⟨false, 27609382550320532⟩), (⟨false, 5368338266351932⟩, ⟨false, 26750850714120713⟩)]⟩,
      some ⟨⟨14611, 122880⟩, ⟨197, 1280⟩, [(⟨false, 4637159946560545⟩, ⟨false, 13020034325439039⟩), (⟨false, 4627865618500019⟩, ⟨false, 12193509470437213⟩), (⟨false, 4600986908247724⟩, ⟨false, 11420539338341647⟩), (⟨false, 4558870372552144⟩, ⟨false, 10697583692050218⟩), (⟨false, 4503625862652991⟩, ⟨false, 10021340835990428⟩)]⟩,
      some ⟨⟨197, 1280⟩, ⟨2511, 10240⟩, [(⟨false, 9092988052651288⟩, ⟨false, 11489167739972626⟩), (⟨false, 8478927362633328⟩, ⟨false, 10141172385886629⟩), (⟨false, 7885307625426949⟩, ⟨false, 8960743623528265⟩), (⟨false, 7316855357630555⟩, ⟨false, 7925797048060816⟩), (⟨false, 6776586754430207⟩, ⟨false, 7017324940230689⟩)]⟩,
      some ⟨⟨2511, 10240⟩, ⟨3, 10⟩, [(⟨false, 1960206850410703⟩, ⟨false, 972864033618999⟩), (⟨false, 1619311516746630⟩, ⟨false, 755129882740902⟩), (⟨false, 1331691592308149⟩, ⟨false, 586597392818136⟩), (⟨false, 1089910355300685⟩, ⟨false, 456037937189967⟩), (⟨false, 888601527073195⟩, ⟨false, 354811319112028⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨42783, 81920⟩, [⟨false, 304239892316830⟩, ⟨false, 208609631365408⟩, ⟨false, 143581021552160⟩, ⟨false, 99160386926322⟩, ⟨false, 68692920624748⟩]⟩,
      some ⟨⟨42783, 81920⟩, ⟨2901, 4096⟩, [⟨false, 119756172473427⟩, ⟨false, 81429019289971⟩, ⟨false, 55641631772322⟩, ⟨false, 38192205051204⟩, ⟨false, 26322696619990⟩]⟩,
      some ⟨⟨2901, 4096⟩, ⟨27891, 32768⟩, [⟨false, 2984868405568447⟩, ⟨false, 2591333922522313⟩, ⟨false, 2255425000959128⟩, ⟨false, 1967778733382088⟩, ⟨false, 1720701786939491⟩]⟩,
      some ⟨⟨27891, 32768⟩, ⟨7929, 8192⟩, [⟨false, 6719022072097563⟩, ⟨false, 6480733656486194⟩, ⟨false, 6253869371561119⟩, ⟨false, 6037789776040122⟩, ⟨false, 5831894803371681⟩]⟩,
      some ⟨⟨7929, 8192⟩, ⟨1023, 1024⟩, [⟨false, 581907881590139⟩, ⟨false, 581130345021943⟩, ⟨false, 580353847386426⟩, ⟨false, 579578387295384⟩, ⟨false, 578803963362463⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S03C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨333, 250⟩ ⟨669, 500⟩ ⟨223867, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S03C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S03C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low2)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low3)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low4)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 5 prawitzN15To19S03C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_low5)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 6 prawitzN15To19S03C0.lowPanels = []))))))))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_high1)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_high2)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 3 prawitzN15To19S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_high3)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val 4 prawitzN15To19S03C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S03C0_high4)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨669, 500⟩ prawitzN15To19S03C0.hHi prawitzN15To19S03C0.c ⟨⟨false, 31653493887371157⟩, ⟨false, 31653493887371159⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 5 prawitzN15To19S03C0.highPanels = []))))))))))))
    prawitzN15To19S03C0_fin

theorem prawitzN15To19Strip03_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip03 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip03_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip03 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip03_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S03C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S03C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S04C0_jsq :
    cellJsquareDI ⟨671, 500⟩ prawitzN15To19S04C0.zetaLo = some ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S04C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2756479072514253⟩, ⟨false, 79136113453054900⟩), (⟨false, 2902230110434550⟩, ⟨false, 78580861458576444⟩), (⟨false, 3043878740160532⟩, ⟨false, 78032980376113026⟩), (⟨false, 3181527415220214⟩, ⟨false, 77492362831372708⟩), (⟨false, 3315276130433422⟩, ⟨false, 76958874709496910⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S04C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨1753, 8960⟩, [(⟨false, 14032262228844750⟩, ⟨false, 44226990684410147⟩), (⟨false, 13924635733084097⟩, ⟨false, 41791522158205544⟩), (⟨false, 13777310567051719⟩, ⟨false, 39521501471051264⟩), (⟨false, 13597521615198433⟩, ⟨false, 37403630688160944⟩), (⟨false, 13391465135456513⟩, ⟨false, 35425814213365586⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S04C0.lowPanels =
      [some ⟨⟨1753, 8960⟩, ⟨3, 10⟩, [(⟨false, 6045996555062189⟩, ⟨false, 4502587589452802⟩), (⟨false, 5299868650579690⟩, ⟨false, 3741617165098237⟩), (⟨false, 4637604641590232⟩, ⟨false, 3114633605280756⟩), (⟨false, 4046884147403607⟩, ⟨false, 2596986830416073⟩), (⟨false, 3529369832633776⟩, ⟨false, 2168770133443494⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S04C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3, 4⟩, [⟨false, 780776619332777⟩, ⟨false, 566222248377818⟩, ⟨false, 413175362773555⟩, ⟨false, 303230340517481⟩, ⟨false, 223731373517351⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S04C0.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 10317210313819776⟩, ⟨false, 9737665116866072⟩, ⟨false, 9213741230619468⟩, ⟨false, 8738749462195720⟩, ⟨false, 8306664997502598⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S04C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨669, 500⟩ ⟨671, 500⟩ ⟨223581, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S04C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2756479072514253⟩, ⟨false, 79136113453054900⟩), (⟨false, 2902230110434550⟩, ⟨false, 78580861458576444⟩), (⟨false, 3043878740160532⟩, ⟨false, 78032980376113026⟩), (⟨false, 3181527415220214⟩, ⟨false, 77492362831372708⟩), (⟨false, 3315276130433422⟩, ⟨false, 76958874709496910⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨1753, 8960⟩, [(⟨false, 14032262228844750⟩, ⟨false, 44226990684410147⟩), (⟨false, 13924635733084097⟩, ⟨false, 41791522158205544⟩), (⟨false, 13777310567051719⟩, ⟨false, 39521501471051264⟩), (⟨false, 13597521615198433⟩, ⟨false, 37403630688160944⟩), (⟨false, 13391465135456513⟩, ⟨false, 35425814213365586⟩)]⟩,
      some ⟨⟨1753, 8960⟩, ⟨3, 10⟩, [(⟨false, 6045996555062189⟩, ⟨false, 4502587589452802⟩), (⟨false, 5299868650579690⟩, ⟨false, 3741617165098237⟩), (⟨false, 4637604641590232⟩, ⟨false, 3114633605280756⟩), (⟨false, 4046884147403607⟩, ⟨false, 2596986830416073⟩), (⟨false, 3529369832633776⟩, ⟨false, 2168770133443494⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3, 4⟩, [⟨false, 780776619332777⟩, ⟨false, 566222248377818⟩, ⟨false, 413175362773555⟩, ⟨false, 303230340517481⟩, ⟨false, 223731373517351⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 10317210313819776⟩, ⟨false, 9737665116866072⟩, ⟨false, 9213741230619468⟩, ⟨false, 8738749462195720⟩, ⟨false, 8306664997502598⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S04C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨669, 500⟩ ⟨671, 500⟩ ⟨223581, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S04C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S04C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S04C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S04C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S04C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S04C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S04C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S04C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S04C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S04C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S04C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨671, 500⟩ prawitzN15To19S04C0.hHi prawitzN15To19S04C0.c ⟨⟨false, 32062381407640081⟩, ⟨false, 32062381407640082⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S04C0.highPanels = []))))))
    prawitzN15To19S04C0_fin

theorem prawitzN15To19Strip04_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip04 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip04_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip04 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip04_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S04C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S04C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S05C0_jsq :
    cellJsquareDI ⟨1347, 1000⟩ prawitzN15To19S05C0.zetaLo = some ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S05C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2780128892211673⟩, ⟨false, 79136113453054900⟩), (⟨false, 2927131464859162⟩, ⟨false, 78580861458576444⟩), (⟨false, 3069996435396774⟩, ⟨false, 78032980376113026⟩), (⟨false, 3208827118700876⟩, ⟨false, 77492362831372708⟩), (⟨false, 3343724350702924⟩, ⟨false, 76958874709496910⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S05C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨3693, 17920⟩, [(⟨false, 15228032524536415⟩, ⟨false, 45351291579927167⟩), (⟨false, 15039756463953460⟩, ⟨false, 42764598199674065⟩), (⟨false, 14813931015178998⟩, ⟨false, 40363734732957149⟩), (⟨false, 14558605687396609⟩, ⟨false, 38132654188304197⟩), (⟨false, 14280536904359210⟩, ⟨false, 36056883000257777⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S05C0.lowPanels =
      [some ⟨⟨3693, 17920⟩, ⟨3, 10⟩, [(⟨false, 5034623797771687⟩, ⟨false, 3378642113874535⟩), (⟨false, 4362519662595103⟩, ⟨false, 2768935915139898⟩), (⟨false, 3771442906906157⟩, ⟨false, 2272835436782248⟩), (⟨false, 3250333290958923⟩, ⟨false, 1868439498230357⟩), (⟨false, 2799168281016363⟩, ⟨false, 1538219211069310⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S05C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨739, 1024⟩, [⟨false, 569338514639815⟩, ⟨false, 400739505534174⟩, ⟨false, 283671508278418⟩, ⟨false, 201880009969444⟩, ⟨false, 144402823103528⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S05C0.highPanels =
      [some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10805293853701222⟩, ⟨false, 10172499336186688⟩, ⟨false, 9605506321891722⟩, ⟨false, 9095537686805828⟩, ⟨false, 8634836646651051⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S05C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨671, 500⟩ ⟨1347, 1000⟩ ⟨892897, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S05C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2780128892211673⟩, ⟨false, 79136113453054900⟩), (⟨false, 2927131464859162⟩, ⟨false, 78580861458576444⟩), (⟨false, 3069996435396774⟩, ⟨false, 78032980376113026⟩), (⟨false, 3208827118700876⟩, ⟨false, 77492362831372708⟩), (⟨false, 3343724350702924⟩, ⟨false, 76958874709496910⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨3693, 17920⟩, [(⟨false, 15228032524536415⟩, ⟨false, 45351291579927167⟩), (⟨false, 15039756463953460⟩, ⟨false, 42764598199674065⟩), (⟨false, 14813931015178998⟩, ⟨false, 40363734732957149⟩), (⟨false, 14558605687396609⟩, ⟨false, 38132654188304197⟩), (⟨false, 14280536904359210⟩, ⟨false, 36056883000257777⟩)]⟩,
      some ⟨⟨3693, 17920⟩, ⟨3, 10⟩, [(⟨false, 5034623797771687⟩, ⟨false, 3378642113874535⟩), (⟨false, 4362519662595103⟩, ⟨false, 2768935915139898⟩), (⟨false, 3771442906906157⟩, ⟨false, 2272835436782248⟩), (⟨false, 3250333290958923⟩, ⟨false, 1868439498230357⟩), (⟨false, 2799168281016363⟩, ⟨false, 1538219211069310⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨739, 1024⟩, [⟨false, 569338514639815⟩, ⟨false, 400739505534174⟩, ⟨false, 283671508278418⟩, ⟨false, 201880009969444⟩, ⟨false, 144402823103528⟩]⟩,
      some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 10805293853701222⟩, ⟨false, 10172499336186688⟩, ⟨false, 9605506321891722⟩, ⟨false, 9095537686805828⟩, ⟨false, 8634836646651051⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S05C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨671, 500⟩ ⟨1347, 1000⟩ ⟨892897, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S05C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S05C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S05C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S05C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S05C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S05C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S05C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S05C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S05C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S05C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨1347, 1000⟩ prawitzN15To19S05C0.hHi prawitzN15To19S05C0.c ⟨⟨false, 32574642506327203⟩, ⟨false, 32574642506327204⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S05C0.highPanels = []))))))
    prawitzN15To19S05C0_fin

theorem prawitzN15To19Strip05_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip05 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip05_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip05 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip05_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S05C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S05C0_ok
  | tail _ hcell =>
    nomatch hcell

private theorem prawitzN15To19S06C0_jsq :
    cellJsquareDI ⟨169, 125⟩ prawitzN15To19S06C0.zetaLo = some ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_low0 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S06C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2803715067521556⟩, ⟨false, 79136113453054900⟩), (⟨false, 2951966179656850⟩, ⟨false, 78580861458576444⟩), (⟨false, 3096044627439441⟩, ⟨false, 78032980376113026⟩), (⟨false, 3236054583295704⟩, ⟨false, 77492362831372708⟩), (⟨false, 3372097720568685⟩, ⟨false, 76958874709496910⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_low1 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S06C0.lowPanels =
      [some ⟨⟨207, 2560⟩, ⟨97, 448⟩, [(⟨false, 16347022612326301⟩, ⟨false, 46234692078768046⟩), (⟨false, 16072050446954168⟩, ⟨false, 43517599254864353⟩), (⟨false, 15763732012462695⟩, ⟨false, 41005646599349739⟩), (⟨false, 15430689580000653⟩, ⟨false, 38679927011518178⟩), (⟨false, 15079995205294160⟩, ⟨false, 36523531096576771⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_low2 :
    evalLowChunk16 [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S06C0.lowPanels =
      [some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 4132342638939811⟩, ⟨false, 2497911416920294⟩), (⟨false, 3539555539063019⟩, ⟨false, 2018529127214899⟩), (⟨false, 3025025561825200⟩, ⟨false, 1633441477274177⟩), (⟨false, 2580547132476924⟩, ⟨false, 1323611795908443⟩), (⟨false, 2187308842408037⟩, ⟨false, 1073950603588412⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_high0 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S06C0.highPanels =
      [some ⟨⟨3, 10⟩, ⟨3, 4⟩, [⟨false, 848448617506516⟩, ⟨false, 618584099701248⟩, ⟨false, 453867077062432⟩, ⟨false, 334982666113450⟩, ⟨false, 248603674767469⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_high1 :
    evalHighChunk16 [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S06C0.highPanels =
      [some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 10892584712648321⟩, ⟨false, 10303686226316104⟩, ⟨false, 9769980543921802⟩, ⟨false, 9285032270370763⟩, ⟨false, 8844726849493985⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN15To19S06C0_fin :
    checkHCellHeaderAndFinish [15, 16, 17, 18, 19] ⟨1347, 1000⟩ ⟨169, 125⟩ ⟨445737, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S06C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨207, 2560⟩, [(⟨false, 2803715067521556⟩, ⟨false, 79136113453054900⟩), (⟨false, 2951966179656850⟩, ⟨false, 78580861458576444⟩), (⟨false, 3096044627439441⟩, ⟨false, 78032980376113026⟩), (⟨false, 3236054583295704⟩, ⟨false, 77492362831372708⟩), (⟨false, 3372097720568685⟩, ⟨false, 76958874709496910⟩)]⟩,
      some ⟨⟨207, 2560⟩, ⟨97, 448⟩, [(⟨false, 16347022612326301⟩, ⟨false, 46234692078768046⟩), (⟨false, 16072050446954168⟩, ⟨false, 43517599254864353⟩), (⟨false, 15763732012462695⟩, ⟨false, 41005646599349739⟩), (⟨false, 15430689580000653⟩, ⟨false, 38679927011518178⟩), (⟨false, 15079995205294160⟩, ⟨false, 36523531096576771⟩)]⟩,
      some ⟨⟨97, 448⟩, ⟨3, 10⟩, [(⟨false, 4132342638939811⟩, ⟨false, 2497911416920294⟩), (⟨false, 3539555539063019⟩, ⟨false, 2018529127214899⟩), (⟨false, 3025025561825200⟩, ⟨false, 1633441477274177⟩), (⟨false, 2580547132476924⟩, ⟨false, 1323611795908443⟩), (⟨false, 2187308842408037⟩, ⟨false, 1073950603588412⟩)]⟩]
      [some ⟨⟨3, 10⟩, ⟨3, 4⟩, [⟨false, 848448617506516⟩, ⟨false, 618584099701248⟩, ⟨false, 453867077062432⟩, ⟨false, 334982666113450⟩, ⟨false, 248603674767469⟩]⟩,
      some ⟨⟨3, 4⟩, ⟨1023, 1024⟩, [⟨false, 10892584712648321⟩, ⟨false, 10303686226316104⟩, ⟨false, 9769980543921802⟩, ⟨false, 9285032270370763⟩, ⟨false, 8844726849493985⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19S06C0_ok :
    checkHCellSpec [15, 16, 17, 18, 19] ⟨1347, 1000⟩ ⟨169, 125⟩ ⟨445737, 500000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN15To19S06C0 = true :=
  checkHCellSpec_of_chunks prawitzN15To19S06C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S06C0_low0)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S06C0_low1)
        ((evalLowChunks_step [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 2 prawitzN15To19S06C0.lowPanels).trans
      (congr (congrArg List.append prawitzN15To19S06C0_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN15To19S06C0.lowPanels = []))))))))
    ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 0 prawitzN15To19S06C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S06C0_high0)
        ((evalHighChunks_step [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val 1 prawitzN15To19S06C0.highPanels).trans
      (congr (congrArg List.append prawitzN15To19S06C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [15, 16, 17, 18, 19] ⟨169, 125⟩ prawitzN15To19S06C0.hHi prawitzN15To19S06C0.c ⟨⟨false, 33088146056190013⟩, ⟨false, 33088146056190015⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN15To19S06C0.highPanels = []))))))
    prawitzN15To19S06C0_fin

theorem prawitzN15To19Strip06_header_ok :
    checkRhoStripHeader [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip06 = true := by
  prawitz_kernel_rfl

theorem prawitzN15To19Strip06_ok :
    checkRhoStripSpec [15, 16, 17, 18, 19] prawitzDefaultEps prawitzFourierTarget prawitzN15To19Strip06 = true := by
  refine checkRhoStripSpec_of_cells prawitzN15To19Strip06_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN15To19S06C0] at hcell
  cases hcell with
  | head => exact prawitzN15To19S06C0_ok
  | tail _ hcell =>
    nomatch hcell

end BerryEsseen
