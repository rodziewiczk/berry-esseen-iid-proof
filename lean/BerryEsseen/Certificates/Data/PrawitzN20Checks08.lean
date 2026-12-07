module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN20

/-!
# Kernel Verification Slice `PrawitzN20Checks08` for n = 20..39 on [6/5, 19/10]

Verifies strips `prawitzN20Strip13` through `prawitzN20Strip15` (`11` cells,
`570` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN20S13C0_jsq :
    cellJsquareDI ⟨51, 40⟩ prawitzN20S13C0.zetaLo = some ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9908154952298494⟩, ⟨false, 98163693959571806⟩), (⟨false, 10057084202352039⟩, ⟨false, 96665348197090828⟩), (⟨false, 10188950479148995⟩, ⟨false, 95217475014479239⟩), (⟨false, 10305096036232947⟩, ⟨false, 93817875778158234⟩), (⟨false, 10406770223098002⟩, ⟨false, 92464461761422168⟩), (⟨false, 10495132671674504⟩, ⟨false, 91155243613982933⟩), (⟨false, 10571258543655750⟩, ⟨false, 89888364519899906⟩), (⟨false, 10636148940640224⟩, ⟨false, 88662133057300243⟩), (⟨false, 10690731361150871⟩, ⟨false, 87474706693046749⟩), (⟨false, 10735855524775871⟩, ⟨false, 86324456813881780⟩), (⟨false, 10772314314412770⟩, ⟨false, 85209833827825816⟩), (⟨false, 10800842026249635⟩, ⟨false, 84129362584149045⟩), (⟨false, 10822118520662139⟩, ⟨false, 83081636395463444⟩), (⟨false, 10836773084617161⟩, ⟨false, 82065316646010942⟩), (⟨false, 10845388025419658⟩, ⟨false, 81079128078884000⟩), (⟨false, 10848502014284979⟩, ⟨false, 80121855532724880⟩), (⟨false, 10846613196956107⟩, ⟨false, 79192423856359139⟩), (⟨false, 10840182087408791⟩, ⟨false, 78289745386369755⟩), (⟨false, 10829634259590531⟩, ⟨false, 77412674913062113⟩), (⟨false, 10815362851117541⟩, ⟨false, 76560208232784952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C0.lowPanels =
      [some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 7759244043275769⟩, ⟨false, 9090176489381192⟩), (⟨false, 7214428631422463⟩, ⟨false, 8159568507729416⟩), (⟨false, 6706822239763169⟩, ⟨false, 7334087168815704⟩), (⟨false, 6234674227904789⟩, ⟨false, 6600532680411049⟩), (⟨false, 5796054278146500⟩, ⟨false, 5947544258866552⟩), (⟨false, 5388950920380569⟩, ⟨false, 5365318866065377⟩), (⟨false, 5011340727783160⟩, ⟨false, 4845376425143625⟩), (⟨false, 4661235853019728⟩, ⟨false, 4380363352045887⟩), (⟨false, 4336715663411461⟩, ⟨false, 3963887742068732⟩), (⟨false, 4035946787655084⟩, ⟨false, 3590380766247259⟩), (⟨false, 3756021735201583⟩, ⟨false, 3254979817859718⟩), (⟨false, 3496920738888552⟩, ⟨false, 2953429749342257⟩), (⟨false, 3257043900860838⟩, ⟨false, 2681999190458798⟩), (⟨false, 3034852138447041⟩, ⟨false, 2437409468468986⟩), (⟨false, 2828942927646470⟩, ⟨false, 2216774083401129⟩), (⟨false, 2638036200611668⟩, ⟨false, 2017547044943063⟩), (⟨false, 2460962031133083⟩, ⟨false, 1837478666855369⟩), (⟨false, 2296649824693023⟩, ⟨false, 1674577652224177⟩), (⟨false, 2144118783716526⟩, ⟨false, 1527078498010591⟩), (⟨false, 2002029674920869⟩, ⟨false, 1393413408059056⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 3665763251143928⟩, ⟨false, 3308243108422731⟩, ⟨false, 3002473662515530⟩, ⟨false, 2738582370814682⟩, ⟨false, 2508843758243709⟩, ⟨false, 2307256549785057⟩, ⟨false, 2129074786615578⟩, ⟨false, 1970599424813980⟩, ⟨false, 1828802944265318⟩, ⟨false, 1701174218781849⟩, ⟨false, 1586114341841081⟩, ⟨false, 1481931496606792⟩, ⟨false, 1387233679143494⟩, ⟨false, 1300864028570817⟩, ⟨false, 1221851915450915⟩, ⟨false, 1149332256407587⟩, ⟨false, 1082610041959261⟩, ⟨false, 1021142136955419⟩, ⟨false, 964414674364292⟩, ⟨false, 911960605730382⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C0.highPanels =
      [some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3579147418775885⟩, ⟨false, 3521025266742579⟩, ⟨false, 3464445611989113⟩, ⟨false, 3409365906305876⟩, ⟨false, 3355744887907704⟩, ⟨false, 3303542536559964⟩, ⟨false, 3253706376117757⟩, ⟨false, 3205544446532024⟩, ⟨false, 3158766225925230⟩, ⟨false, 3113334919083662⟩, ⟨false, 3069214833549434⟩, ⟨false, 3026371342041345⟩, ⟨false, 2984770846345591⟩, ⟨false, 2944380742611724⟩, ⟨false, 2905169387992228⟩, ⟨false, 2867106068567142⟩, ⟨false, 2830160968497817⟩, ⟨false, 2794305140356642⟩, ⟨false, 2759510476582031⟩, ⟨false, 2725749682010374⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9908154952298494⟩, ⟨false, 98163693959571806⟩), (⟨false, 10057084202352039⟩, ⟨false, 96665348197090828⟩), (⟨false, 10188950479148995⟩, ⟨false, 95217475014479239⟩), (⟨false, 10305096036232947⟩, ⟨false, 93817875778158234⟩), (⟨false, 10406770223098002⟩, ⟨false, 92464461761422168⟩), (⟨false, 10495132671674504⟩, ⟨false, 91155243613982933⟩), (⟨false, 10571258543655750⟩, ⟨false, 89888364519899906⟩), (⟨false, 10636148940640224⟩, ⟨false, 88662133057300243⟩), (⟨false, 10690731361150871⟩, ⟨false, 87474706693046749⟩), (⟨false, 10735855524775871⟩, ⟨false, 86324456813881780⟩), (⟨false, 10772314314412770⟩, ⟨false, 85209833827825816⟩), (⟨false, 10800842026249635⟩, ⟨false, 84129362584149045⟩), (⟨false, 10822118520662139⟩, ⟨false, 83081636395463444⟩), (⟨false, 10836773084617161⟩, ⟨false, 82065316646010942⟩), (⟨false, 10845388025419658⟩, ⟨false, 81079128078884000⟩), (⟨false, 10848502014284979⟩, ⟨false, 80121855532724880⟩), (⟨false, 10846613196956107⟩, ⟨false, 79192423856359139⟩), (⟨false, 10840182087408791⟩, ⟨false, 78289745386369755⟩), (⟨false, 10829634259590531⟩, ⟨false, 77412674913062113⟩), (⟨false, 10815362851117541⟩, ⟨false, 76560208232784952⟩)]⟩,
      some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 7759244043275769⟩, ⟨false, 9090176489381192⟩), (⟨false, 7214428631422463⟩, ⟨false, 8159568507729416⟩), (⟨false, 6706822239763169⟩, ⟨false, 7334087168815704⟩), (⟨false, 6234674227904789⟩, ⟨false, 6600532680411049⟩), (⟨false, 5796054278146500⟩, ⟨false, 5947544258866552⟩), (⟨false, 5388950920380569⟩, ⟨false, 5365318866065377⟩), (⟨false, 5011340727783160⟩, ⟨false, 4845376425143625⟩), (⟨false, 4661235853019728⟩, ⟨false, 4380363352045887⟩), (⟨false, 4336715663411461⟩, ⟨false, 3963887742068732⟩), (⟨false, 4035946787655084⟩, ⟨false, 3590380766247259⟩), (⟨false, 3756021735201583⟩, ⟨false, 3254979817859718⟩), (⟨false, 3496920738888552⟩, ⟨false, 2953429749342257⟩), (⟨false, 3257043900860838⟩, ⟨false, 2681999190458798⟩), (⟨false, 3034852138447041⟩, ⟨false, 2437409468468986⟩), (⟨false, 2828942927646470⟩, ⟨false, 2216774083401129⟩), (⟨false, 2638036200611668⟩, ⟨false, 2017547044943063⟩), (⟨false, 2460962031133083⟩, ⟨false, 1837478666855369⟩), (⟨false, 2296649824693023⟩, ⟨false, 1674577652224177⟩), (⟨false, 2144118783716526⟩, ⟨false, 1527078498010591⟩), (⟨false, 2002029674920869⟩, ⟨false, 1393413408059056⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 3665763251143928⟩, ⟨false, 3308243108422731⟩, ⟨false, 3002473662515530⟩, ⟨false, 2738582370814682⟩, ⟨false, 2508843758243709⟩, ⟨false, 2307256549785057⟩, ⟨false, 2129074786615578⟩, ⟨false, 1970599424813980⟩, ⟨false, 1828802944265318⟩, ⟨false, 1701174218781849⟩, ⟨false, 1586114341841081⟩, ⟨false, 1481931496606792⟩, ⟨false, 1387233679143494⟩, ⟨false, 1300864028570817⟩, ⟨false, 1221851915450915⟩, ⟨false, 1149332256407587⟩, ⟨false, 1082610041959261⟩, ⟨false, 1021142136955419⟩, ⟨false, 964414674364292⟩, ⟨false, 911960605730382⟩]⟩,
      some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3579147418775885⟩, ⟨false, 3521025266742579⟩, ⟨false, 3464445611989113⟩, ⟨false, 3409365906305876⟩, ⟨false, 3355744887907704⟩, ⟨false, 3303542536559964⟩, ⟨false, 3253706376117757⟩, ⟨false, 3205544446532024⟩, ⟨false, 3158766225925230⟩, ⟨false, 3113334919083662⟩, ⟨false, 3069214833549434⟩, ⟨false, 3026371342041345⟩, ⟨false, 2984770846345591⟩, ⟨false, 2944380742611724⟩, ⟨false, 2905169387992228⟩, ⟨false, 2867106068567142⟩, ⟨false, 2830160968497817⟩, ⟨false, 2794305140356642⟩, ⟨false, 2759510476582031⟩, ⟨false, 2725749682010374⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S13C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S13C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S13C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C0.hHi prawitzN20S13C0.c ⟨⟨false, 25321662721226158⟩, ⟨false, 25321662721226159⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S13C0.highPanels = []))))))
    prawitzN20S13C0_fin

theorem prawitzN20S13C0_ok :
    checkHCellSpec [20] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C0 = true :=
  checkHCellSpec_of_cons prawitzN20S13C0_20To39_ok

private theorem prawitzN20S13C1_jsq :
    cellJsquareDI ⟨51, 40⟩ prawitzN20S13C1.zetaLo = some ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11191, 89600⟩, [(⟨false, 8334826686356204⟩, ⟨false, 95701179430607745⟩), (⟨false, 8490807226038561⟩, ⟨false, 94358543512124104⟩), (⟨false, 8632563761313866⟩, ⟨false, 93056481734712220⟩), (⟨false, 8761053713777367⟩, ⟨false, 91793425461130411⟩), (⟨false, 8877178516207912⟩, ⟨false, 90567875812749740⟩), (⟨false, 8981783850082747⟩, ⟨false, 89378395700566718⟩), (⟨false, 9075662039711404⟩, ⟨false, 88223645381034372⟩), (⟨false, 9159559537194342⟩, ⟨false, 87102417560568285⟩), (⟨false, 9234175203676084⟩, ⟨false, 86013322991668448⟩), (⟨false, 9300154357660737⟩, ⟨false, 84955157471343572⟩), (⟨false, 9358106762976409⟩, ⟨false, 83926768784189188⟩), (⟨false, 9408603301520646⟩, ⟨false, 82927053846462641⟩), (⟨false, 9452178365527455⟩, ⟨false, 81954954342214159⟩), (⟨false, 9489332105125696⟩, ⟨false, 81009457842581199⟩), (⟨false, 9520532539856823⟩, ⟨false, 80089594507564494⟩), (⟨false, 9546217542304140⟩, ⟨false, 79194435146993474⟩), (⟨false, 9566796701500407⟩, ⟨false, 78323172374904196⟩), (⟨false, 9582653073324167⟩, ⟨false, 77474969247735076⟩), (⟨false, 9594144824665494⟩, ⟨false, 76648915316844587⟩), (⟨false, 9601606777738082⟩, ⟨false, 75844226198046821⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C1.lowPanels =
      [some ⟨⟨11191, 89600⟩, ⟨13, 50⟩, [(⟨false, 8416875509606933⟩, ⟨false, 11549262806894230⟩), (⟨false, 7881791991829114⟩, ⟨false, 10462793260524690⟩), (⟨false, 7380150941893360⟩, ⟨false, 9491350733611997⟩), (⟨false, 6910598196465996⟩, ⟨false, 8621105428623269⟩), (⟨false, 6471577379489644⟩, ⟨false, 7840106704896799⟩), (⟨false, 6061426338048068⟩, ⟨false, 7137999254125604⟩), (⟨false, 5678445448130478⟩, ⟨false, 6505785918177084⟩), (⟨false, 5320945110222417⟩, ⟨false, 5935628975862738⟩), (⟨false, 4987277932428637⟩, ⟨false, 5420683228027582⟩), (⟨false, 4675859720382138⟩, ⟨false, 4954955426656206⟩), (⟨false, 4385182351814476⟩, ⟨false, 4533185579697770⟩), (⟨false, 4113357762917963⟩, ⟨false, 4150746463877258⟩), (⟨false, 3859333366942911⟩, ⟨false, 3803558328826275⟩), (⟨false, 3622321513114569⟩, ⟨false, 3488016306244727⟩), (⟨false, 3401059837004500⟩, ⟨false, 3200928470618205⟩), (⟨false, 3194394068089973⟩, ⟨false, 2939462851842604⟩), (⟨false, 3001266779454620⟩, ⟨false, 2701101989892829⟩), (⟨false, 2820707611300241⟩, ⟨false, 2483603859453892⟩), (⟨false, 2651824728028082⟩, ⟨false, 2284968187917549⟩), (⟨false, 2493797314888032⟩, ⟨false, 2103407351175951⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1851, 2048⟩, [⟨false, 4315530386691856⟩, ⟨false, 3939679851190922⟩, ⟨false, 3612591218511714⟩, ⟨false, 3326569043764779⟩, ⟨false, 3074477557369023⟩, ⟨false, 2850740401379985⟩, ⟨false, 2650904291638165⟩, ⟨false, 2471400706962250⟩, ⟨false, 2309502002710607⟩, ⟨false, 2162570469413072⟩, ⟨false, 2029005965364196⟩, ⟨false, 1907199251354021⟩, ⟨false, 1795743036621870⟩, ⟨false, 1693454693626719⟩, ⟨false, 1599331306278179⟩, ⟨false, 1512515196820916⟩, ⟨false, 1432140710492121⟩, ⟨false, 1357711325310521⟩, ⟨false, 1288697099750732⟩, ⟨false, 1224590939125575⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C1.highPanels =
      [some ⟨⟨1851, 2048⟩, ⟨1023, 1024⟩, [⟨false, 3997091313099203⟩, ⟨false, 3943333491678953⟩, ⟨false, 3890667303018275⟩, ⟨false, 3839067409421143⟩, ⟨false, 3788577674175509⟩, ⟨false, 3739245655213271⟩, ⟨false, 3690915262601242⟩, ⟨false, 3643562855941379⟩, ⟨false, 3597195182130303⟩, ⟨false, 3552833774591516⟩, ⟨false, 3509505238084131⟩, ⟨false, 3467260679119489⟩, ⟨false, 3425953275614100⟩, ⟨false, 3385561530823352⟩, ⟨false, 3346064509157532⟩, ⟨false, 3307441820842019⟩, ⟨false, 3269673607010594⟩, ⟨false, 3232740525219261⟩, ⟨false, 3196623735368415⟩, ⟨false, 3161304886021486⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨11191, 89600⟩, [(⟨false, 8334826686356204⟩, ⟨false, 95701179430607745⟩), (⟨false, 8490807226038561⟩, ⟨false, 94358543512124104⟩), (⟨false, 8632563761313866⟩, ⟨false, 93056481734712220⟩), (⟨false, 8761053713777367⟩, ⟨false, 91793425461130411⟩), (⟨false, 8877178516207912⟩, ⟨false, 90567875812749740⟩), (⟨false, 8981783850082747⟩, ⟨false, 89378395700566718⟩), (⟨false, 9075662039711404⟩, ⟨false, 88223645381034372⟩), (⟨false, 9159559537194342⟩, ⟨false, 87102417560568285⟩), (⟨false, 9234175203676084⟩, ⟨false, 86013322991668448⟩), (⟨false, 9300154357660737⟩, ⟨false, 84955157471343572⟩), (⟨false, 9358106762976409⟩, ⟨false, 83926768784189188⟩), (⟨false, 9408603301520646⟩, ⟨false, 82927053846462641⟩), (⟨false, 9452178365527455⟩, ⟨false, 81954954342214159⟩), (⟨false, 9489332105125696⟩, ⟨false, 81009457842581199⟩), (⟨false, 9520532539856823⟩, ⟨false, 80089594507564494⟩), (⟨false, 9546217542304140⟩, ⟨false, 79194435146993474⟩), (⟨false, 9566796701500407⟩, ⟨false, 78323172374904196⟩), (⟨false, 9582653073324167⟩, ⟨false, 77474969247735076⟩), (⟨false, 9594144824665494⟩, ⟨false, 76648915316844587⟩), (⟨false, 9601606777738082⟩, ⟨false, 75844226198046821⟩)]⟩,
      some ⟨⟨11191, 89600⟩, ⟨13, 50⟩, [(⟨false, 8416875509606933⟩, ⟨false, 11549262806894230⟩), (⟨false, 7881791991829114⟩, ⟨false, 10462793260524690⟩), (⟨false, 7380150941893360⟩, ⟨false, 9491350733611997⟩), (⟨false, 6910598196465996⟩, ⟨false, 8621105428623269⟩), (⟨false, 6471577379489644⟩, ⟨false, 7840106704896799⟩), (⟨false, 6061426338048068⟩, ⟨false, 7137999254125604⟩), (⟨false, 5678445448130478⟩, ⟨false, 6505785918177084⟩), (⟨false, 5320945110222417⟩, ⟨false, 5935628975862738⟩), (⟨false, 4987277932428637⟩, ⟨false, 5420683228027582⟩), (⟨false, 4675859720382138⟩, ⟨false, 4954955426656206⟩), (⟨false, 4385182351814476⟩, ⟨false, 4533185579697770⟩), (⟨false, 4113357762917963⟩, ⟨false, 4150746463877258⟩), (⟨false, 3859333366942911⟩, ⟨false, 3803558328826275⟩), (⟨false, 3622321513114569⟩, ⟨false, 3488016306244727⟩), (⟨false, 3401059837004500⟩, ⟨false, 3200928470618205⟩), (⟨false, 3194394068089973⟩, ⟨false, 2939462851842604⟩), (⟨false, 3001266779454620⟩, ⟨false, 2701101989892829⟩), (⟨false, 2820707611300241⟩, ⟨false, 2483603859453892⟩), (⟨false, 2651824728028082⟩, ⟨false, 2284968187917549⟩), (⟨false, 2493797314888032⟩, ⟨false, 2103407351175951⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1851, 2048⟩, [⟨false, 4315530386691856⟩, ⟨false, 3939679851190922⟩, ⟨false, 3612591218511714⟩, ⟨false, 3326569043764779⟩, ⟨false, 3074477557369023⟩, ⟨false, 2850740401379985⟩, ⟨false, 2650904291638165⟩, ⟨false, 2471400706962250⟩, ⟨false, 2309502002710607⟩, ⟨false, 2162570469413072⟩, ⟨false, 2029005965364196⟩, ⟨false, 1907199251354021⟩, ⟨false, 1795743036621870⟩, ⟨false, 1693454693626719⟩, ⟨false, 1599331306278179⟩, ⟨false, 1512515196820916⟩, ⟨false, 1432140710492121⟩, ⟨false, 1357711325310521⟩, ⟨false, 1288697099750732⟩, ⟨false, 1224590939125575⟩]⟩,
      some ⟨⟨1851, 2048⟩, ⟨1023, 1024⟩, [⟨false, 3997091313099203⟩, ⟨false, 3943333491678953⟩, ⟨false, 3890667303018275⟩, ⟨false, 3839067409421143⟩, ⟨false, 3788577674175509⟩, ⟨false, 3739245655213271⟩, ⟨false, 3690915262601242⟩, ⟨false, 3643562855941379⟩, ⟨false, 3597195182130303⟩, ⟨false, 3552833774591516⟩, ⟨false, 3509505238084131⟩, ⟨false, 3467260679119489⟩, ⟨false, 3425953275614100⟩, ⟨false, 3385561530823352⟩, ⟨false, 3346064509157532⟩, ⟨false, 3307441820842019⟩, ⟨false, 3269673607010594⟩, ⟨false, 3232740525219261⟩, ⟨false, 3196623735368415⟩, ⟨false, 3161304886021486⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S13C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S13C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S13C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C1.hHi prawitzN20S13C1.c ⟨⟨false, 22738386207504970⟩, ⟨false, 22738386207504971⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S13C1.highPanels = []))))))
    prawitzN20S13C1_fin

theorem prawitzN20S13C1_ok :
    checkHCellSpec [20] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C1 = true :=
  checkHCellSpec_of_cons prawitzN20S13C1_20To39_ok

private theorem prawitzN20S13C2_jsq :
    cellJsquareDI ⟨51, 40⟩ prawitzN20S13C2.zetaLo = some ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨907, 12800⟩, [(⟨false, 2172450431657636⟩, ⟨false, 68906355359294768⟩), (⟨false, 2257278759496542⟩, ⟨false, 68513491952160605⟩), (⟨false, 2340168008073630⟩, ⟨false, 68124885458152870⟩), (⟨false, 2421157840023506⟩, ⟨false, 67740464093033754⟩), (⟨false, 2500287138769112⟩, ⟨false, 67360172114979386⟩), (⟨false, 2577594612188251⟩, ⟨false, 66983971049645870⟩), (⟨false, 2653117262187058⟩, ⟨false, 66611796522626539⟩), (⟨false, 2726891634608733⟩, ⟨false, 66243592355774206⟩), (⟨false, 2798954273022795⟩, ⟨false, 65879306709185753⟩), (⟨false, 2869339984265455⟩, ⟨false, 65518907427000824⟩), (⟨false, 2938083195347496⟩, ⟨false, 65162326761816208⟩), (⟨false, 3005217951861326⟩, ⟨false, 64809514342703537⟩), (⟨false, 3070777838889962⟩, ⟨false, 64460421207564149⟩), (⟨false, 3134794888051820⟩, ⟨false, 64115002734628545⟩), (⟨false, 3197300986061581⟩, ⟨false, 63773224185336786⟩), (⟨false, 3258327390547720⟩, ⟨false, 63435022951719874⟩), (⟨false, 3317905507442676⟩, ⟨false, 63100352789684507⟩), (⟨false, 3376064768227970⟩, ⟨false, 62769168117064274⟩), (⟨false, 3432834567972429⟩, ⟨false, 62441424082934209⟩), (⟨false, 3488243771349830⟩, ⟨false, 62117079136514226⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C2.lowPanels =
      [some ⟨⟨907, 12800⟩, ⟨9227, 44800⟩, [(⟨false, 12245090342501798⟩, ⟨false, 38849223800176388⟩), (⟨false, 11982421255272550⟩, ⟨false, 36944496623723528⟩), (⟨false, 11714638724553254⟩, ⟨false, 35163932632441517⟩), (⟨false, 11444295708764353⟩, ⟨false, 33497310481804928⟩), (⟨false, 11173458646184679⟩, ⟨false, 31935397049722253⟩), (⟨false, 10903788961164484⟩, ⟨false, 30469841624100004⟩), (⟨false, 10636610542782555⟩, ⟨false, 29093081901859129⟩), (⟨false, 10372966797699884⟩, ⟨false, 27798260812772852⟩), (⟨false, 10113668599072989⟩, ⟨false, 26579152785238956⟩), (⟨false, 9859334547190345⟩, ⟨false, 25430098327352843⟩), (⟨false, 9610424740527044⟩, ⟨false, 24345945935883288⟩), (⟨false, 9367269071879261⟩, ⟨false, 23322000467338401⟩), (⟨false, 9130090908177280⟩, ⟨false, 22353977211524713⟩), (⟨false, 8899026880265257⟩, ⟨false, 21437961000828450⟩), (⟨false, 8674143396789816⟩, ⟨false, 20570369769606983⟩), (⟨false, 8455450401309776⟩, ⟨false, 19747922049067492⟩), (⟨false, 8242912811235251⟩, ⟨false, 18967607945130775⟩), (⟨false, 8036460009024382⟩, ⟨false, 18226663201163771⟩), (⟨false, 7835993698340913⟩, ⟨false, 17522545995100334⟩), (⟨false, 7641394389016912⟩, ⟨false, 16852916162213577⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 2 prawitzN20S13C2.lowPanels =
      [some ⟨⟨9227, 44800⟩, ⟨13, 50⟩, [(⟨false, 1432657694591975⟩, ⟨false, 914277488844148⟩), (⟨false, 1239122810104169⟩, ⟨false, 754776192720544⟩), (⟨false, 1070297444984451⟩, ⟨false, 623541148763291⟩), (⟨false, 923424622349640⟩, ⟨false, 515484721636670⟩), (⟨false, 795944059530249⟩, ⟨false, 426449075272031⟩), (⟨false, 685512888339216⟩, ⟨false, 353033701500302⟩), (⟨false, 590011602687267⟩, ⟨false, 292455402816474⟩), (⟨false, 507540154237637⟩, ⟨false, 242434538300938⟩), (⟨false, 436407753376940⟩, ⟨false, 201102538021385⟩), (⟨false, 375118917970601⟩, ⟨false, 166926653588702⟩), (⟨false, 322357560777458⟩, ⟨false, 138648687198243⟩), (⟨false, 276970353017140⟩, ⟨false, 115235065473563⟩), (⟨false, 237950197014439⟩, ⟨false, 95836127385824⟩), (⟨false, 204420347608785⟩, ⟨false, 79752901198801⟩), (⟨false, 175095989821509⟩, ⟨false, 66409972825793⟩), (⟨false, 150046013713741⟩, ⟨false, 55333312453434⟩), (⟨false, 128646030696214⟩, ⟨false, 46132140046022⟩), (⟨false, 110354889990197⟩, ⟨false, 38484083237394⟩), (⟨false, 94713099897825⟩, ⟨false, 32123021056633⟩), (⟨false, 81330259016920⟩, ⟨false, 26829120280788⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C2.highPanels =
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 413465370629671⟩, ⟨false, 319410350542012⟩, ⟨false, 247819988510301⟩, ⟨false, 193066306488500⟩, ⟨false, 150998440074398⟩, ⟨false, 118536959441061⟩, ⟨false, 93352348863076⟩, ⟨false, 73753469617801⟩, ⟨false, 58467865355471⟩, ⟨false, 46500232437581⟩, ⟨false, 37095662652209⟩, ⟨false, 29679286463782⟩, ⟨false, 23811293064990⟩, ⟨false, 19153708014725⟩, ⟨false, 15445718663351⟩, ⟨false, 12485250600071⟩, ⟨false, 10115141524244⟩, ⟨false, 8212714873807⟩, ⟨false, 6681872752612⟩, ⟨false, 5446791840341⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C2.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7360556491454355⟩, ⟨false, 7042277398446945⟩, ⟨false, 6748131812342697⟩, ⟨false, 6475728871608613⟩, ⟨false, 6223011537275063⟩, ⟨false, 5988195424330291⟩, ⟨false, 5769475649233911⟩, ⟨false, 5565372203145201⟩, ⟨false, 5374566917210984⟩, ⟨false, 5195883750373702⟩, ⟨false, 5028318987172755⟩, ⟨false, 4871026550037923⟩, ⟨false, 4723027318182338⟩, ⟨false, 4583562752599025⟩, ⟨false, 4451950156799652⟩, ⟨false, 4327574018428586⟩, ⟨false, 4209878429823579⟩, ⟨false, 4098360444929898⟩, ⟨false, 3992564249596165⟩, ⟨false, 3892223312977696⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S13C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨907, 12800⟩, [(⟨false, 2172450431657636⟩, ⟨false, 68906355359294768⟩), (⟨false, 2257278759496542⟩, ⟨false, 68513491952160605⟩), (⟨false, 2340168008073630⟩, ⟨false, 68124885458152870⟩), (⟨false, 2421157840023506⟩, ⟨false, 67740464093033754⟩), (⟨false, 2500287138769112⟩, ⟨false, 67360172114979386⟩), (⟨false, 2577594612188251⟩, ⟨false, 66983971049645870⟩), (⟨false, 2653117262187058⟩, ⟨false, 66611796522626539⟩), (⟨false, 2726891634608733⟩, ⟨false, 66243592355774206⟩), (⟨false, 2798954273022795⟩, ⟨false, 65879306709185753⟩), (⟨false, 2869339984265455⟩, ⟨false, 65518907427000824⟩), (⟨false, 2938083195347496⟩, ⟨false, 65162326761816208⟩), (⟨false, 3005217951861326⟩, ⟨false, 64809514342703537⟩), (⟨false, 3070777838889962⟩, ⟨false, 64460421207564149⟩), (⟨false, 3134794888051820⟩, ⟨false, 64115002734628545⟩), (⟨false, 3197300986061581⟩, ⟨false, 63773224185336786⟩), (⟨false, 3258327390547720⟩, ⟨false, 63435022951719874⟩), (⟨false, 3317905507442676⟩, ⟨false, 63100352789684507⟩), (⟨false, 3376064768227970⟩, ⟨false, 62769168117064274⟩), (⟨false, 3432834567972429⟩, ⟨false, 62441424082934209⟩), (⟨false, 3488243771349830⟩, ⟨false, 62117079136514226⟩)]⟩,
      some ⟨⟨907, 12800⟩, ⟨9227, 44800⟩, [(⟨false, 12245090342501798⟩, ⟨false, 38849223800176388⟩), (⟨false, 11982421255272550⟩, ⟨false, 36944496623723528⟩), (⟨false, 11714638724553254⟩, ⟨false, 35163932632441517⟩), (⟨false, 11444295708764353⟩, ⟨false, 33497310481804928⟩), (⟨false, 11173458646184679⟩, ⟨false, 31935397049722253⟩), (⟨false, 10903788961164484⟩, ⟨false, 30469841624100004⟩), (⟨false, 10636610542782555⟩, ⟨false, 29093081901859129⟩), (⟨false, 10372966797699884⟩, ⟨false, 27798260812772852⟩), (⟨false, 10113668599072989⟩, ⟨false, 26579152785238956⟩), (⟨false, 9859334547190345⟩, ⟨false, 25430098327352843⟩), (⟨false, 9610424740527044⟩, ⟨false, 24345945935883288⟩), (⟨false, 9367269071879261⟩, ⟨false, 23322000467338401⟩), (⟨false, 9130090908177280⟩, ⟨false, 22353977211524713⟩), (⟨false, 8899026880265257⟩, ⟨false, 21437961000828450⟩), (⟨false, 8674143396789816⟩, ⟨false, 20570369769606983⟩), (⟨false, 8455450401309776⟩, ⟨false, 19747922049067492⟩), (⟨false, 8242912811235251⟩, ⟨false, 18967607945130775⟩), (⟨false, 8036460009024382⟩, ⟨false, 18226663201163771⟩), (⟨false, 7835993698340913⟩, ⟨false, 17522545995100334⟩), (⟨false, 7641394389016912⟩, ⟨false, 16852916162213577⟩)]⟩,
      some ⟨⟨9227, 44800⟩, ⟨13, 50⟩, [(⟨false, 1432657694591975⟩, ⟨false, 914277488844148⟩), (⟨false, 1239122810104169⟩, ⟨false, 754776192720544⟩), (⟨false, 1070297444984451⟩, ⟨false, 623541148763291⟩), (⟨false, 923424622349640⟩, ⟨false, 515484721636670⟩), (⟨false, 795944059530249⟩, ⟨false, 426449075272031⟩), (⟨false, 685512888339216⟩, ⟨false, 353033701500302⟩), (⟨false, 590011602687267⟩, ⟨false, 292455402816474⟩), (⟨false, 507540154237637⟩, ⟨false, 242434538300938⟩), (⟨false, 436407753376940⟩, ⟨false, 201102538021385⟩), (⟨false, 375118917970601⟩, ⟨false, 166926653588702⟩), (⟨false, 322357560777458⟩, ⟨false, 138648687198243⟩), (⟨false, 276970353017140⟩, ⟨false, 115235065473563⟩), (⟨false, 237950197014439⟩, ⟨false, 95836127385824⟩), (⟨false, 204420347608785⟩, ⟨false, 79752901198801⟩), (⟨false, 175095989821509⟩, ⟨false, 66409972825793⟩), (⟨false, 150046013713741⟩, ⟨false, 55333312453434⟩), (⟨false, 128646030696214⟩, ⟨false, 46132140046022⟩), (⟨false, 110354889990197⟩, ⟨false, 38484083237394⟩), (⟨false, 94713099897825⟩, ⟨false, 32123021056633⟩), (⟨false, 81330259016920⟩, ⟨false, 26829120280788⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 413465370629671⟩, ⟨false, 319410350542012⟩, ⟨false, 247819988510301⟩, ⟨false, 193066306488500⟩, ⟨false, 150998440074398⟩, ⟨false, 118536959441061⟩, ⟨false, 93352348863076⟩, ⟨false, 73753469617801⟩, ⟨false, 58467865355471⟩, ⟨false, 46500232437581⟩, ⟨false, 37095662652209⟩, ⟨false, 29679286463782⟩, ⟨false, 23811293064990⟩, ⟨false, 19153708014725⟩, ⟨false, 15445718663351⟩, ⟨false, 12485250600071⟩, ⟨false, 10115141524244⟩, ⟨false, 8212714873807⟩, ⟨false, 6681872752612⟩, ⟨false, 5446791840341⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7360556491454355⟩, ⟨false, 7042277398446945⟩, ⟨false, 6748131812342697⟩, ⟨false, 6475728871608613⟩, ⟨false, 6223011537275063⟩, ⟨false, 5988195424330291⟩, ⟨false, 5769475649233911⟩, ⟨false, 5565372203145201⟩, ⟨false, 5374566917210984⟩, ⟨false, 5195883750373702⟩, ⟨false, 5028318987172755⟩, ⟨false, 4871026550037923⟩, ⟨false, 4723027318182338⟩, ⟨false, 4583562752599025⟩, ⟨false, 4451950156799652⟩, ⟨false, 4327574018428586⟩, ⟨false, 4209878429823579⟩, ⟨false, 4098360444929898⟩, ⟨false, 3992564249596165⟩, ⟨false, 3892223312977696⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S13C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S13C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C2_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 2 prawitzN20S13C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S13C2_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S13C2.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 0 prawitzN20S13C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val 1 prawitzN20S13C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S13C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ prawitzN20S13C2.hHi prawitzN20S13C2.c ⟨⟨false, 21402087193805235⟩, ⟨false, 21402087193805236⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S13C2.highPanels = []))))))
    prawitzN20S13C2_fin

theorem prawitzN20S13C2_ok :
    checkHCellSpec [20] ⟨253, 200⟩ ⟨51, 40⟩ ⟨913759, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S13C2 = true :=
  checkHCellSpec_of_cons prawitzN20S13C2_20To39_ok

theorem prawitzN20Strip13_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip13 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip13_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip13 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip13_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S13C0, prawitzN20S13C1, prawitzN20S13C2] at hcell
  cases hcell with
  | head => exact prawitzN20S13C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S13C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S13C2_20To39_ok
      | tail _ hcell =>
        nomatch hcell

theorem prawitzN20Strip13_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip13 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip13_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip13 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip13_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S13C0, prawitzN20S13C1, prawitzN20S13C2] at hcell
  cases hcell with
  | head => exact prawitzN20S13C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S13C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S13C2_ok
      | tail _ hcell =>
        nomatch hcell

private theorem prawitzN20S14C0_jsq :
    cellJsquareDI ⟨257, 200⟩ prawitzN20S14C0.zetaLo = some ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 12358721602111761⟩, ⟨false, 101837291277513785⟩), (⟨false, 12452187944320458⟩, ⟨false, 100061329389196623⟩), (⟨false, 12525508477647718⟩, ⟨false, 98357187544049273⟩), (⟨false, 12580814861843724⟩, ⟨false, 96721012882921597⟩), (⟨false, 12620042220225315⟩, ⟨false, 95149191054704363⟩), (⟨false, 12644943416845232⟩, ⟨false, 93638325674920588⟩), (⟨false, 12657104530054252⟩, ⟨false, 92185262252465611⟩), (⟨false, 12657964950971122⟩, ⟨false, 90787112537146127⟩), (⟨false, 12648825333332527⟩, ⟨false, 89440930165155242⟩), (⟨false, 12630850247506297⟩, ⟨false, 88144068452357253⟩), (⟨false, 12605097223310041⟩, ⟨false, 86894038821531218⟩), (⟨false, 12572520378082458⟩, ⟨false, 85688500067973651⟩), (⟨false, 12533979923769933⟩, ⟨false, 84525246706512070⟩), (⟨false, 12490250826279217⟩, ⟨false, 83402203346664822⟩), (⟨false, 12442030691239688⟩, ⟨false, 82317415154253019⟩), (⟨false, 12389946943923731⟩, ⟨false, 81269040138263261⟩), (⟨false, 12334563365224201⟩, ⟨false, 80255424962142932⟩), (⟨false, 12276386040238173⟩, ⟨false, 79274948637541743⟩), (⟨false, 12215868771113464⟩, ⟨false, 78325974001060352⟩), (⟨false, 12153418001340378⟩, ⟨false, 77407043049021028⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C0.lowPanels =
      [some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 6020003763036919⟩, ⟨false, 5456923380220544⟩), (⟨false, 5514412424380073⟩, ⟨false, 4802604815224927⟩), (⟨false, 5048840235300469⟩, ⟨false, 4232033437404743⟩), (⟨false, 4620914610536734⟩, ⟨false, 3733700258361735⟩), (⟨false, 4228167497606033⟩, ⟨false, 3297798510467895⟩), (⟨false, 3868123459507493⟩, ⟨false, 2915953411217391⟩), (⟨false, 3538359477545318⟩, ⟨false, 2580997627851622⟩), (⟨false, 3236544149942714⟩, ⟨false, 2286784297409252⟩), (⟨false, 2960462002790426⟩, ⟨false, 2028030969629541⟩), (⟨false, 2708027154432691⟩, ⟨false, 1800189062943957⟩), (⟨false, 2477289465990349⟩, ⟨false, 1599334413760199⟩), (⟨false, 2266435480313270⟩, ⟨false, 1422075301756004⟩), (⟨false, 2073785831375648⟩, ⟨false, 1265474985348240⟩), (⟨false, 1897790344334604⟩, ⟨false, 1126986311085980⟩), (⟨false, 1736504802648572⟩, ⟨false, 1004396391883431⟩), (⟨false, 1586398596649344⟩, ⟨false, 895779700604169⟩), (⟨false, 1449944987815504⟩, ⟨false, 799458212689678⟩), (⟨false, 1325828700601360⟩, ⟨false, 713967466495607⟩), (⟨false, 1212873232047436⟩, ⟨false, 638027602591730⟩), (⟨false, 1110023797216796⟩, ⟨false, 570518601429101⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1791, 2048⟩, [⟨false, 2480376755026228⟩, ⟨false, 2170977258438403⟩, ⟨false, 1912141511728295⟩, ⟨false, 1693620695689618⟩, ⟨false, 1507676890928739⟩, ⟨false, 1348224695512890⟩, ⟨false, 1210522531362380⟩, ⟨false, 1090800960236254⟩, ⟨false, 986158622824105⟩, ⟨false, 894035904736629⟩, ⟨false, 812636646069969⟩, ⟨false, 740565367160094⟩, ⟨false, 676479936834813⟩, ⟨false, 619276979941263⟩, ⟨false, 568041523872398⟩, ⟨false, 521965290480687⟩, ⟨false, 480392504246418⟩, ⟨false, 442871034862504⟩, ⟨false, 408911313171524⟩, ⟨false, 378120176907527⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C0.highPanels =
      [some ⟨⟨1791, 2048⟩, ⟨1023, 1024⟩, [⟨false, 5225318306673093⟩, ⟨false, 5103161162417482⟩, ⟨false, 4985805479275858⟩, ⟨false, 4873040141601273⟩, ⟨false, 4764664053790014⟩, ⟨false, 4660485642061387⟩, ⟨false, 4560322382076788⟩, ⟨false, 4464445407970514⟩, ⟨false, 4373007895128422⟩, ⟨false, 4285158193362905⟩, ⟨false, 4200744571839381⟩, ⟨false, 4119622377373803⟩, ⟨false, 4041653688310428⟩, ⟨false, 3966706985994273⟩, ⟨false, 3894656842902459⟩, ⟨false, 3825383626551218⟩, ⟨false, 3758773218344720⟩, ⟨false, 3694716746578386⟩, ⟨false, 3633110332853015⟩, ⟨false, 3573854851197310⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 12358721602111761⟩, ⟨false, 101837291277513785⟩), (⟨false, 12452187944320458⟩, ⟨false, 100061329389196623⟩), (⟨false, 12525508477647718⟩, ⟨false, 98357187544049273⟩), (⟨false, 12580814861843724⟩, ⟨false, 96721012882921597⟩), (⟨false, 12620042220225315⟩, ⟨false, 95149191054704363⟩), (⟨false, 12644943416845232⟩, ⟨false, 93638325674920588⟩), (⟨false, 12657104530054252⟩, ⟨false, 92185262252465611⟩), (⟨false, 12657964950971122⟩, ⟨false, 90787112537146127⟩), (⟨false, 12648825333332527⟩, ⟨false, 89440930165155242⟩), (⟨false, 12630850247506297⟩, ⟨false, 88144068452357253⟩), (⟨false, 12605097223310041⟩, ⟨false, 86894038821531218⟩), (⟨false, 12572520378082458⟩, ⟨false, 85688500067973651⟩), (⟨false, 12533979923769933⟩, ⟨false, 84525246706512070⟩), (⟨false, 12490250826279217⟩, ⟨false, 83402203346664822⟩), (⟨false, 12442030691239688⟩, ⟨false, 82317415154253019⟩), (⟨false, 12389946943923731⟩, ⟨false, 81269040138263261⟩), (⟨false, 12334563365224201⟩, ⟨false, 80255424962142932⟩), (⟨false, 12276386040238173⟩, ⟨false, 79274948637541743⟩), (⟨false, 12215868771113464⟩, ⟨false, 78325974001060352⟩), (⟨false, 12153418001340378⟩, ⟨false, 77407043049021028⟩)]⟩,
      some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 6020003763036919⟩, ⟨false, 5456923380220544⟩), (⟨false, 5514412424380073⟩, ⟨false, 4802604815224927⟩), (⟨false, 5048840235300469⟩, ⟨false, 4232033437404743⟩), (⟨false, 4620914610536734⟩, ⟨false, 3733700258361735⟩), (⟨false, 4228167497606033⟩, ⟨false, 3297798510467895⟩), (⟨false, 3868123459507493⟩, ⟨false, 2915953411217391⟩), (⟨false, 3538359477545318⟩, ⟨false, 2580997627851622⟩), (⟨false, 3236544149942714⟩, ⟨false, 2286784297409252⟩), (⟨false, 2960462002790426⟩, ⟨false, 2028030969629541⟩), (⟨false, 2708027154432691⟩, ⟨false, 1800189062943957⟩), (⟨false, 2477289465990349⟩, ⟨false, 1599334413760199⟩), (⟨false, 2266435480313270⟩, ⟨false, 1422075301756004⟩), (⟨false, 2073785831375648⟩, ⟨false, 1265474985348240⟩), (⟨false, 1897790344334604⟩, ⟨false, 1126986311085980⟩), (⟨false, 1736504802648572⟩, ⟨false, 1004396391883431⟩), (⟨false, 1586398596649344⟩, ⟨false, 895779700604169⟩), (⟨false, 1449944987815504⟩, ⟨false, 799458212689678⟩), (⟨false, 1325828700601360⟩, ⟨false, 713967466495607⟩), (⟨false, 1212873232047436⟩, ⟨false, 638027602591730⟩), (⟨false, 1110023797216796⟩, ⟨false, 570518601429101⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1791, 2048⟩, [⟨false, 2480376755026228⟩, ⟨false, 2170977258438403⟩, ⟨false, 1912141511728295⟩, ⟨false, 1693620695689618⟩, ⟨false, 1507676890928739⟩, ⟨false, 1348224695512890⟩, ⟨false, 1210522531362380⟩, ⟨false, 1090800960236254⟩, ⟨false, 986158622824105⟩, ⟨false, 894035904736629⟩, ⟨false, 812636646069969⟩, ⟨false, 740565367160094⟩, ⟨false, 676479936834813⟩, ⟨false, 619276979941263⟩, ⟨false, 568041523872398⟩, ⟨false, 521965290480687⟩, ⟨false, 480392504246418⟩, ⟨false, 442871034862504⟩, ⟨false, 408911313171524⟩, ⟨false, 378120176907527⟩]⟩,
      some ⟨⟨1791, 2048⟩, ⟨1023, 1024⟩, [⟨false, 5225318306673093⟩, ⟨false, 5103161162417482⟩, ⟨false, 4985805479275858⟩, ⟨false, 4873040141601273⟩, ⟨false, 4764664053790014⟩, ⟨false, 4660485642061387⟩, ⟨false, 4560322382076788⟩, ⟨false, 4464445407970514⟩, ⟨false, 4373007895128422⟩, ⟨false, 4285158193362905⟩, ⟨false, 4200744571839381⟩, ⟨false, 4119622377373803⟩, ⟨false, 4041653688310428⟩, ⟨false, 3966706985994273⟩, ⟨false, 3894656842902459⟩, ⟨false, 3825383626551218⟩, ⟨false, 3758773218344720⟩, ⟨false, 3694716746578386⟩, ⟨false, 3633110332853015⟩, ⟨false, 3573854851197310⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S14C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S14C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C0.hHi prawitzN20S14C0.c ⟨⟨false, 26313194944237038⟩, ⟨false, 26313194944237039⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C0.highPanels = []))))))
    prawitzN20S14C0_fin

theorem prawitzN20S14C0_ok :
    checkHCellSpec [20] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C0 = true :=
  checkHCellSpec_of_cons prawitzN20S14C0_20To39_ok

private theorem prawitzN20S14C1_jsq :
    cellJsquareDI ⟨257, 200⟩ prawitzN20S14C1.zetaLo = some ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9377173833148134⟩, ⟨false, 99037103316032648⟩), (⟨false, 9525615631965321⟩, ⟨false, 97551716671754942⟩), (⟨false, 9657899241626142⟩, ⟨false, 96115272483204424⟩), (⟨false, 9775264672301949⟩, ⟨false, 94725684741238964⟩), (⟨false, 9878854216550035⟩, ⟨false, 93380973931260227⟩), (⟨false, 9969735069883946⟩, ⟨false, 92079254981710464⟩), (⟨false, 10048899040866571⟩, ⟨false, 90818731332319399⟩), (⟨false, 10117267702070860⟩, ⟨false, 89597766756081244⟩), (⟨false, 10175705021089850⟩, ⟨false, 88414755182990600⟩), (⟨false, 10225003909505557⟩, ⟨false, 87268055434989406⟩), (⟨false, 10265899405284924⟩, ⟨false, 86156187705580791⟩), (⟨false, 10299077167800958⟩, ⟨false, 85077742258775710⟩), (⟨false, 10325173617809186⟩, ⟨false, 84031374432579229⟩), (⟨false, 10344779327143735⟩, ⟨false, 83015800764230323⟩), (⟨false, 10358442179499725⟩, ⟨false, 82029798026446981⟩), (⟨false, 10366670317596853⟩, ⟨false, 81072199269454051⟩), (⟨false, 10369934891004026⟩, ⟨false, 80141891002960940⟩), (⟨false, 10368672617956980⟩, ⟨false, 79237885178844765⟩), (⟨false, 10363288173615551⟩, ⟨false, 78359194868567006⟩), (⟨false, 10354156416380395⟩, ⟨false, 77504755885969668⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C1.lowPanels =
      [some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 7731291112751819⟩, ⟨false, 9670732754030562⟩), (⟨false, 7205663184844450⟩, ⟨false, 8700436750908083⟩), (⟨false, 6714200476292643⟩, ⟨false, 7837754855993332⟩), (⟨false, 6255553290182911⟩, ⟨false, 7069404204599159⟩), (⟨false, 5828146718594951⟩, ⟨false, 6383921780010064⟩), (⟨false, 5430281994905241⟩, ⟨false, 5771390846205891⟩), (⟨false, 5060209289978988⟩, ⟨false, 5223211766728037⟩), (⟨false, 4716179149560468⟩, ⟨false, 4731909565012976⟩), (⟨false, 4396478032269470⟩, ⟨false, 4290971959515829⟩), (⟨false, 4099452080648335⟩, ⟨false, 3894712727818708⟩), (⟨false, 3823522245681965⟩, ⟨false, 3538156166926227⟩), (⟨false, 3567193114382117⟩, ⟨false, 3216939161722645⟩), (⟨false, 3328688261744147⟩, ⟨false, 2927227982012343⟩), (⟨false, 3106791376015159⟩, ⟨false, 2665647426408551⟩), (⟨false, 2900813284035984⟩, ⟨false, 2429220339327201⟩), (⟨false, 2709522066696287⟩, ⟨false, 2215315862246052⟩), (⟨false, 2531791542455540⟩, ⟨false, 2021605055757423⟩), (⟨false, 2366590670327161⟩, ⟨false, 1846022755748453⟩), (⟨false, 2212974261344628⟩, ⟨false, 1686734714177950⟩), (⟨false, 2070074796678671⟩, ⟨false, 1542109229599743⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 3794451331102371⟩, ⟨false, 3432099620339798⟩, ⟨false, 3119309549467762⟩, ⟨false, 2848059065625491⟩, ⟨false, 2611210563051817⟩, ⟨false, 2402850396332142⟩, ⟨false, 2218323276957621⟩, ⟨false, 2053912334056165⟩, ⟨false, 1906698453984704⟩, ⟨false, 1774111432092048⟩, ⟨false, 1654127284138928⟩, ⟨false, 1545439740302566⟩, ⟨false, 1446612215556307⟩, ⟨false, 1356448400809108⟩, ⟨false, 1273942865206576⟩, ⟨false, 1198243274121615⟩, ⟨false, 1128621252980904⟩, ⟨false, 1064449728080429⟩, ⟨false, 1005134395898250⟩, ⟨false, 950268962848907⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C1.highPanels =
      [some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3590493342733363⟩, ⟨false, 3532482392674242⟩, ⟨false, 3475983382119890⟩, ⟨false, 3420955083575664⟩, ⟨false, 3367357497773740⟩, ⟨false, 3315151811652414⟩, ⟨false, 3264654399393119⟩, ⟨false, 3216372838450088⟩, ⟨false, 3169449179349330⟩, ⟨false, 3123847683733183⟩, ⟨false, 3079533669481455⟩, ⟨false, 3036473475369914⟩, ⟨false, 2994634427082087⟩, ⟨false, 2953984804516166⟩, ⟨false, 2914493810331515⟩, ⟨false, 2876131539681898⟩, ⟨false, 2838868951084983⟩, ⟨false, 2802677838380019⟩, ⟨false, 2767530803727784⟩, ⟨false, 2733401231609071⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9377173833148134⟩, ⟨false, 99037103316032648⟩), (⟨false, 9525615631965321⟩, ⟨false, 97551716671754942⟩), (⟨false, 9657899241626142⟩, ⟨false, 96115272483204424⟩), (⟨false, 9775264672301949⟩, ⟨false, 94725684741238964⟩), (⟨false, 9878854216550035⟩, ⟨false, 93380973931260227⟩), (⟨false, 9969735069883946⟩, ⟨false, 92079254981710464⟩), (⟨false, 10048899040866571⟩, ⟨false, 90818731332319399⟩), (⟨false, 10117267702070860⟩, ⟨false, 89597766756081244⟩), (⟨false, 10175705021089850⟩, ⟨false, 88414755182990600⟩), (⟨false, 10225003909505557⟩, ⟨false, 87268055434989406⟩), (⟨false, 10265899405284924⟩, ⟨false, 86156187705580791⟩), (⟨false, 10299077167800958⟩, ⟨false, 85077742258775710⟩), (⟨false, 10325173617809186⟩, ⟨false, 84031374432579229⟩), (⟨false, 10344779327143735⟩, ⟨false, 83015800764230323⟩), (⟨false, 10358442179499725⟩, ⟨false, 82029798026446981⟩), (⟨false, 10366670317596853⟩, ⟨false, 81072199269454051⟩), (⟨false, 10369934891004026⟩, ⟨false, 80141891002960940⟩), (⟨false, 10368672617956980⟩, ⟨false, 79237885178844765⟩), (⟨false, 10363288173615551⟩, ⟨false, 78359194868567006⟩), (⟨false, 10354156416380395⟩, ⟨false, 77504755885969668⟩)]⟩,
      some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 7731291112751819⟩, ⟨false, 9670732754030562⟩), (⟨false, 7205663184844450⟩, ⟨false, 8700436750908083⟩), (⟨false, 6714200476292643⟩, ⟨false, 7837754855993332⟩), (⟨false, 6255553290182911⟩, ⟨false, 7069404204599159⟩), (⟨false, 5828146718594951⟩, ⟨false, 6383921780010064⟩), (⟨false, 5430281994905241⟩, ⟨false, 5771390846205891⟩), (⟨false, 5060209289978988⟩, ⟨false, 5223211766728037⟩), (⟨false, 4716179149560468⟩, ⟨false, 4731909565012976⟩), (⟨false, 4396478032269470⟩, ⟨false, 4290971959515829⟩), (⟨false, 4099452080648335⟩, ⟨false, 3894712727818708⟩), (⟨false, 3823522245681965⟩, ⟨false, 3538156166926227⟩), (⟨false, 3567193114382117⟩, ⟨false, 3216939161722645⟩), (⟨false, 3328688261744147⟩, ⟨false, 2927227982012343⟩), (⟨false, 3106791376015159⟩, ⟨false, 2665647426408551⟩), (⟨false, 2900813284035984⟩, ⟨false, 2429220339327201⟩), (⟨false, 2709522066696287⟩, ⟨false, 2215315862246052⟩), (⟨false, 2531791542455540⟩, ⟨false, 2021605055757423⟩), (⟨false, 2366590670327161⟩, ⟨false, 1846022755748453⟩), (⟨false, 2212974261344628⟩, ⟨false, 1686734714177950⟩), (⟨false, 2070074796678671⟩, ⟨false, 1542109229599743⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 3794451331102371⟩, ⟨false, 3432099620339798⟩, ⟨false, 3119309549467762⟩, ⟨false, 2848059065625491⟩, ⟨false, 2611210563051817⟩, ⟨false, 2402850396332142⟩, ⟨false, 2218323276957621⟩, ⟨false, 2053912334056165⟩, ⟨false, 1906698453984704⟩, ⟨false, 1774111432092048⟩, ⟨false, 1654127284138928⟩, ⟨false, 1545439740302566⟩, ⟨false, 1446612215556307⟩, ⟨false, 1356448400809108⟩, ⟨false, 1273942865206576⟩, ⟨false, 1198243274121615⟩, ⟨false, 1128621252980904⟩, ⟨false, 1064449728080429⟩, ⟨false, 1005134395898250⟩, ⟨false, 950268962848907⟩]⟩,
      some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3590493342733363⟩, ⟨false, 3532482392674242⟩, ⟨false, 3475983382119890⟩, ⟨false, 3420955083575664⟩, ⟨false, 3367357497773740⟩, ⟨false, 3315151811652414⟩, ⟨false, 3264654399393119⟩, ⟨false, 3216372838450088⟩, ⟨false, 3169449179349330⟩, ⟨false, 3123847683733183⟩, ⟨false, 3079533669481455⟩, ⟨false, 3036473475369914⟩, ⟨false, 2994634427082087⟩, ⟨false, 2953984804516166⟩, ⟨false, 2914493810331515⟩, ⟨false, 2876131539681898⟩, ⟨false, 2838868951084983⟩, ⟨false, 2802677838380019⟩, ⟨false, 2767530803727784⟩, ⟨false, 2733401231609071⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S14C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S14C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C1.hHi prawitzN20S14C1.c ⟨⟨false, 23648206334888771⟩, ⟨false, 23648206334888773⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C1.highPanels = []))))))
    prawitzN20S14C1_fin

theorem prawitzN20S14C1_ok :
    checkHCellSpec [20] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C1 = true :=
  checkHCellSpec_of_cons prawitzN20S14C1_20To39_ok

private theorem prawitzN20S14C2_jsq :
    cellJsquareDI ⟨257, 200⟩ prawitzN20S14C2.zetaLo = some ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨877, 8960⟩, [(⟨false, 4887541591051432⟩, ⟨false, 85582829528684139⟩), (⟨false, 5033495683994683⟩, ⟨false, 84749482857551315⟩), (⟨false, 5172577085155612⟩, ⟨false, 83932418867954798⟩), (⟨false, 5305061428991909⟩, ⟨false, 83131236616485062⟩), (⟨false, 5431203681297707⟩, ⟨false, 82345552318793394⟩), (⟨false, 5551254700012309⟩, ⟨false, 81574992151639285⟩), (⟨false, 5665455957171847⟩, ⟨false, 80819190905283937⟩), (⟨false, 5774039881733364⟩, ⟨false, 80077868135440924⟩), (⟨false, 5877237810588962⟩, ⟨false, 79350702077169372⟩), (⟨false, 5975262848585126⟩, ⟨false, 78637268243694549⟩), (⟨false, 6068318935176157⟩, ⟨false, 77937239556368768⟩), (⟨false, 6156605623458761⟩, ⟨false, 77250298492464734⟩), (⟨false, 6240314959994346⟩, ⟨false, 76576135347346054⟩), (⟨false, 6319631759782164⟩, ⟨false, 75914447438918384⟩), (⟨false, 6394733871303026⟩, ⟨false, 75264941053691651⟩), (⟨false, 6465792431989009⟩, ⟨false, 74627330238734083⟩), (⟨false, 6532972114461765⟩, ⟨false, 74001336582646366⟩), (⟨false, 6596431363870015⟩, ⟨false, 73386763654761887⟩), (⟨false, 6656322626644918⟩, ⟨false, 72783375004570366⟩), (⟨false, 6712792570980742⟩, ⟨false, 72190817979526611⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C2.lowPanels =
      [some ⟨⟨877, 8960⟩, ⟨13, 50⟩, [(⟨false, 11439085013964974⟩, ⟨false, 23097125198536866⟩), (⟨false, 10918720171958334⟩, ⟨false, 21473657558418635⟩), (⟨false, 10422990379636667⟩, ⟨false, 19990539115177474⟩), (⟨false, 9951479630967775⟩, ⟨false, 18632802613568244⟩), (⟨false, 9503483362218896⟩, ⟨false, 17387389316633183⟩), (⟨false, 9078111825131840⟩, ⟨false, 16242870667596827⟩), (⟨false, 8674365365161771⟩, ⟨false, 15189214602212109⟩), (⟨false, 8291188629692799⟩, ⟨false, 14217588851400785⟩), (⟨false, 7927509037820147⟩, ⟨false, 13320194953042736⟩), (⟨false, 7582263550257094⟩, ⟨false, 12490127813575089⟩), (⟨false, 7254416791666021⟩, ⟨false, 11721256573932122⟩), (⟨false, 6942972826385246⟩, ⟨false, 11008123279926611⟩), (⟨false, 6646982316966638⟩, ⟨false, 10345856466358728⟩), (⟨false, 6365170832138103⟩, ⟨false, 9730097262666668⟩), (⟨false, 6096969278505902⟩, ⟨false, 9156936036560778⟩), (⟨false, 5841888135290932⟩, ⟨false, 8622857927577419⟩), (⟨false, 5599116883473794⟩, ⟨false, 8124695898407240⟩), (⟨false, 5367911929143459⟩, ⟨false, 7659590159171056⟩), (⟨false, 5147589322795916⟩, ⟨false, 7224953007430322⟩), (⟨false, 4937518471497645⟩, ⟨false, 6818438281847038⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C2.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1725, 2048⟩, [⟨false, 1564880041222866⟩, ⟨false, 1333095050024447⟩, ⟨false, 1142654964364266⟩, ⟨false, 984861841088639⟩, ⟨false, 853101523059838⟩, ⟨false, 742294973362124⟩, ⟨false, 648504126631610⟩, ⟨false, 568602651400964⟩, ⟨false, 500205057559536⟩, ⟨false, 441347804880968⟩, ⟨false, 390527176680863⟩, ⟨false, 346460429612815⟩, ⟨false, 308104076984093⟩, ⟨false, 274602504540436⟩, ⟨false, 245248954969548⟩, ⟨false, 219455640606036⟩, ⟨false, 196730645892589⟩, ⟨false, 176659920896049⟩, ⟨false, 158893123405928⟩, ⟨false, 143132216400174⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C2.highPanels =
      [some ⟨⟨1725, 2048⟩, ⟨1023, 1024⟩, [⟨false, 6785404187128764⟩, ⟨false, 6578798921993492⟩, ⟨false, 6382251587926509⟩, ⟨false, 6195170474457189⟩, ⟨false, 6017002362218553⟩, ⟨false, 5847379233587632⟩, ⟨false, 5685723332953164⟩, ⟨false, 5531532931408406⟩, ⟨false, 5384383357466817⟩, ⟨false, 5243876941421256⟩, ⟨false, 5109641179208030⟩, ⟨false, 4981436638882233⟩, ⟨false, 4858904706709080⟩, ⟨false, 4741667383693928⟩, ⟨false, 4629436618130491⟩, ⟨false, 4521942129300065⟩, ⟨false, 4418930223951018⟩, ⟨false, 4320162695623333⟩, ⟨false, 4225415800818314⟩, ⟨false, 4134491102614666⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S14C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨877, 8960⟩, [(⟨false, 4887541591051432⟩, ⟨false, 85582829528684139⟩), (⟨false, 5033495683994683⟩, ⟨false, 84749482857551315⟩), (⟨false, 5172577085155612⟩, ⟨false, 83932418867954798⟩), (⟨false, 5305061428991909⟩, ⟨false, 83131236616485062⟩), (⟨false, 5431203681297707⟩, ⟨false, 82345552318793394⟩), (⟨false, 5551254700012309⟩, ⟨false, 81574992151639285⟩), (⟨false, 5665455957171847⟩, ⟨false, 80819190905283937⟩), (⟨false, 5774039881733364⟩, ⟨false, 80077868135440924⟩), (⟨false, 5877237810588962⟩, ⟨false, 79350702077169372⟩), (⟨false, 5975262848585126⟩, ⟨false, 78637268243694549⟩), (⟨false, 6068318935176157⟩, ⟨false, 77937239556368768⟩), (⟨false, 6156605623458761⟩, ⟨false, 77250298492464734⟩), (⟨false, 6240314959994346⟩, ⟨false, 76576135347346054⟩), (⟨false, 6319631759782164⟩, ⟨false, 75914447438918384⟩), (⟨false, 6394733871303026⟩, ⟨false, 75264941053691651⟩), (⟨false, 6465792431989009⟩, ⟨false, 74627330238734083⟩), (⟨false, 6532972114461765⟩, ⟨false, 74001336582646366⟩), (⟨false, 6596431363870015⟩, ⟨false, 73386763654761887⟩), (⟨false, 6656322626644918⟩, ⟨false, 72783375004570366⟩), (⟨false, 6712792570980742⟩, ⟨false, 72190817979526611⟩)]⟩,
      some ⟨⟨877, 8960⟩, ⟨13, 50⟩, [(⟨false, 11439085013964974⟩, ⟨false, 23097125198536866⟩), (⟨false, 10918720171958334⟩, ⟨false, 21473657558418635⟩), (⟨false, 10422990379636667⟩, ⟨false, 19990539115177474⟩), (⟨false, 9951479630967775⟩, ⟨false, 18632802613568244⟩), (⟨false, 9503483362218896⟩, ⟨false, 17387389316633183⟩), (⟨false, 9078111825131840⟩, ⟨false, 16242870667596827⟩), (⟨false, 8674365365161771⟩, ⟨false, 15189214602212109⟩), (⟨false, 8291188629692799⟩, ⟨false, 14217588851400785⟩), (⟨false, 7927509037820147⟩, ⟨false, 13320194953042736⟩), (⟨false, 7582263550257094⟩, ⟨false, 12490127813575089⟩), (⟨false, 7254416791666021⟩, ⟨false, 11721256573932122⟩), (⟨false, 6942972826385246⟩, ⟨false, 11008123279926611⟩), (⟨false, 6646982316966638⟩, ⟨false, 10345856466358728⟩), (⟨false, 6365170832138103⟩, ⟨false, 9730097262666668⟩), (⟨false, 6096969278505902⟩, ⟨false, 9156936036560778⟩), (⟨false, 5841888135290932⟩, ⟨false, 8622857927577419⟩), (⟨false, 5599116883473794⟩, ⟨false, 8124695898407240⟩), (⟨false, 5367911929143459⟩, ⟨false, 7659590159171056⟩), (⟨false, 5147589322795916⟩, ⟨false, 7224953007430322⟩), (⟨false, 4937518471497645⟩, ⟨false, 6818438281847038⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1725, 2048⟩, [⟨false, 1564880041222866⟩, ⟨false, 1333095050024447⟩, ⟨false, 1142654964364266⟩, ⟨false, 984861841088639⟩, ⟨false, 853101523059838⟩, ⟨false, 742294973362124⟩, ⟨false, 648504126631610⟩, ⟨false, 568602651400964⟩, ⟨false, 500205057559536⟩, ⟨false, 441347804880968⟩, ⟨false, 390527176680863⟩, ⟨false, 346460429612815⟩, ⟨false, 308104076984093⟩, ⟨false, 274602504540436⟩, ⟨false, 245248954969548⟩, ⟨false, 219455640606036⟩, ⟨false, 196730645892589⟩, ⟨false, 176659920896049⟩, ⟨false, 158893123405928⟩, ⟨false, 143132216400174⟩]⟩,
      some ⟨⟨1725, 2048⟩, ⟨1023, 1024⟩, [⟨false, 6785404187128764⟩, ⟨false, 6578798921993492⟩, ⟨false, 6382251587926509⟩, ⟨false, 6195170474457189⟩, ⟨false, 6017002362218553⟩, ⟨false, 5847379233587632⟩, ⟨false, 5685723332953164⟩, ⟨false, 5531532931408406⟩, ⟨false, 5384383357466817⟩, ⟨false, 5243876941421256⟩, ⟨false, 5109641179208030⟩, ⟨false, 4981436638882233⟩, ⟨false, 4858904706709080⟩, ⟨false, 4741667383693928⟩, ⟨false, 4629436618130491⟩, ⟨false, 4521942129300065⟩, ⟨false, 4418930223951018⟩, ⟨false, 4320162695623333⟩, ⟨false, 4225415800818314⟩, ⟨false, 4134491102614666⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S14C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S14C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S14C2_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C2.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 0 prawitzN20S14C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val 1 prawitzN20S14C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S14C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ prawitzN20S14C2.hHi prawitzN20S14C2.c ⟨⟨false, 22267956496028552⟩, ⟨false, 22267956496028553⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S14C2.highPanels = []))))))
    prawitzN20S14C2_fin

theorem prawitzN20S14C2_ok :
    checkHCellSpec [20] ⟨51, 40⟩ ⟨257, 200⟩ ⟨910821, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S14C2 = true :=
  checkHCellSpec_of_cons prawitzN20S14C2_20To39_ok

theorem prawitzN20Strip14_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip14 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip14_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip14 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip14_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S14C0, prawitzN20S14C1, prawitzN20S14C2] at hcell
  cases hcell with
  | head => exact prawitzN20S14C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S14C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S14C2_20To39_ok
      | tail _ hcell =>
        nomatch hcell

theorem prawitzN20Strip14_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip14 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip14_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip14 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip14_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S14C0, prawitzN20S14C1, prawitzN20S14C2] at hcell
  cases hcell with
  | head => exact prawitzN20S14C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S14C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S14C2_ok
      | tail _ hcell =>
        nomatch hcell

private theorem prawitzN20S15C0_jsq :
    cellJsquareDI ⟨261, 200⟩ prawitzN20S15C0.zetaLo = some ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 10493008326325173⟩, ⟨false, 98163693959571806⟩), (⟨false, 10650846123506597⟩, ⟨false, 96665348197090828⟩), (⟨false, 10790592685661559⟩, ⟨false, 95217475014479239⟩), (⟨false, 10913667763416969⟩, ⟨false, 93817875778158234⟩), (⟨false, 11021393911281914⟩, ⟨false, 92464461761422168⟩), (⟨false, 11114998899894258⟩, ⟨false, 91155243613982933⟩), (⟨false, 11195621283667835⟩, ⟨false, 89888364519899906⟩), (⟨false, 11264321958403693⟩, ⟨false, 88662133057300243⟩), (⟨false, 11322083432959836⟩, ⟨false, 87474706693046749⟩), (⟨false, 11369805665294319⟩, ⟨false, 86324456813881780⟩), (⟨false, 11408328935959867⟩, ⟨false, 85209833827825816⟩), (⟨false, 11438431586736031⟩, ⟨false, 84129362584149045⟩), (⟨false, 11460834397674353⟩, ⟨false, 83081636395463444⟩), (⟨false, 11476204660699565⟩, ⟨false, 82065316646010942⟩), (⟨false, 11485159970581370⟩, ⟨false, 81079128078884000⟩), (⟨false, 11488271752673117⟩, ⟨false, 80121855532724880⟩), (⟨false, 11486068545491837⟩, ⟨false, 79192423856359139⟩), (⟨false, 11479039054981745⟩, ⟨false, 78289745386369755⟩), (⟨false, 11467634996154641⟩, ⟨false, 77412674913062113⟩), (⟨false, 11452273736729903⟩, ⟨false, 76560208232784952⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C0.lowPanels =
      [some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 8095122666664316⟩, ⟨false, 9072130174161349⟩), (⟨false, 7516845162395559⟩, ⟨false, 8140818370750921⟩), (⟨false, 6977999940933748⟩, ⟨false, 7314702677207702⟩), (⟨false, 6476759073643804⟩, ⟨false, 6580583711141571⟩), (⟨false, 6011098748966055⟩, ⟨false, 5927100409862330⟩), (⟨false, 5578904465664939⟩, ⟨false, 5344448859389702⟩), (⟨false, 5178045102383392⟩, ⟨false, 4824147595882875⟩), (⟨false, 4806423962388413⟩, ⟨false, 4358841216383025⟩), (⟨false, 4461283534035480⟩, ⟨false, 3942135637996812⟩), (⟨false, 4140584201848036⟩, ⟨false, 3568459560465513⟩), (⟨false, 3844010751587174⟩, ⟨false, 3232947672572415⟩), (⟨false, 3569615245964065⟩, ⟨false, 2931341942923911⟩), (⟨false, 3315625068480235⟩, ⟨false, 2659907986240129⟩), (⟨false, 3080424406377046⟩, ⟨false, 2415364026221397⟩), (⟨false, 2862538150030709⟩, ⟨false, 2194820408441053⟩), (⟨false, 2660617813124379⟩, ⟨false, 1995727970131574⟩), (⟨false, 2473429155826228⟩, ⟨false, 1815833863125106⟩), (⟨false, 2299239855147280⟩, ⟨false, 1653143663618770⟩), (⟨false, 2137714481555324⟩, ⟨false, 1505888797566538⟩), (⟨false, 1987999924739274⟩, ⟨false, 1372498471192982⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1661, 2048⟩, [⟨false, 854712921184275⟩, ⟨false, 698757494732052⟩, ⟨false, 573734702031953⟩, ⟨false, 472897506497344⟩, ⟨false, 391254947937464⟩, ⟨false, 324890287250648⟩, ⟨false, 270706481474092⟩, ⟨false, 226286170309281⟩, ⟨false, 189712177537779⟩, ⟨false, 159499744378830⟩, ⟨false, 134349220879180⟩, ⟨false, 113351541678578⟩, ⟨false, 95922231162885⟩, ⟨false, 81401980828477⟩, ⟨false, 69263087020428⟩, ⟨false, 59065387949922⟩, ⟨false, 50304692333650⟩, ⟨false, 42959257296639⟩, ⟨false, 36781957370196⟩, ⟨false, 31571075579023⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C0.highPanels =
      [some ⟨⟨1661, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7685590878768948⟩, ⟨false, 7416669150773119⟩, ⟨false, 7165147696651790⟩, ⟨false, 6929643025892508⟩, ⟨false, 6708896060355294⟩, ⟨false, 6501760128829030⟩, ⟨false, 6307190171324230⟩, ⟨false, 6124233027777138⟩, ⟨false, 5952018699068320⟩, ⟨false, 5790765294017804⟩, ⟨false, 5638867387083190⟩, ⟨false, 5495587804286188⟩, ⟨false, 5360317028157347⟩, ⟨false, 5232496465314287⟩, ⟨false, 5111613766396010⟩, ⟨false, 4997198602505500⟩, ⟨false, 4888818851903292⟩, ⟨false, 4786077155499939⟩, ⟨false, 4688607803992901⟩, ⟨false, 4596073923337453⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 10493008326325173⟩, ⟨false, 98163693959571806⟩), (⟨false, 10650846123506597⟩, ⟨false, 96665348197090828⟩), (⟨false, 10790592685661559⟩, ⟨false, 95217475014479239⟩), (⟨false, 10913667763416969⟩, ⟨false, 93817875778158234⟩), (⟨false, 11021393911281914⟩, ⟨false, 92464461761422168⟩), (⟨false, 11114998899894258⟩, ⟨false, 91155243613982933⟩), (⟨false, 11195621283667835⟩, ⟨false, 89888364519899906⟩), (⟨false, 11264321958403693⟩, ⟨false, 88662133057300243⟩), (⟨false, 11322083432959836⟩, ⟨false, 87474706693046749⟩), (⟨false, 11369805665294319⟩, ⟨false, 86324456813881780⟩), (⟨false, 11408328935959867⟩, ⟨false, 85209833827825816⟩), (⟨false, 11438431586736031⟩, ⟨false, 84129362584149045⟩), (⟨false, 11460834397674353⟩, ⟨false, 83081636395463444⟩), (⟨false, 11476204660699565⟩, ⟨false, 82065316646010942⟩), (⟨false, 11485159970581370⟩, ⟨false, 81079128078884000⟩), (⟨false, 11488271752673117⟩, ⟨false, 80121855532724880⟩), (⟨false, 11486068545491837⟩, ⟨false, 79192423856359139⟩), (⟨false, 11479039054981745⟩, ⟨false, 78289745386369755⟩), (⟨false, 11467634996154641⟩, ⟨false, 77412674913062113⟩), (⟨false, 11452273736729903⟩, ⟨false, 76560208232784952⟩)]⟩,
      some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 8095122666664316⟩, ⟨false, 9072130174161349⟩), (⟨false, 7516845162395559⟩, ⟨false, 8140818370750921⟩), (⟨false, 6977999940933748⟩, ⟨false, 7314702677207702⟩), (⟨false, 6476759073643804⟩, ⟨false, 6580583711141571⟩), (⟨false, 6011098748966055⟩, ⟨false, 5927100409862330⟩), (⟨false, 5578904465664939⟩, ⟨false, 5344448859389702⟩), (⟨false, 5178045102383392⟩, ⟨false, 4824147595882875⟩), (⟨false, 4806423962388413⟩, ⟨false, 4358841216383025⟩), (⟨false, 4461283534035480⟩, ⟨false, 3942135637996812⟩), (⟨false, 4140584201848036⟩, ⟨false, 3568459560465513⟩), (⟨false, 3844010751587174⟩, ⟨false, 3232947672572415⟩), (⟨false, 3569615245964065⟩, ⟨false, 2931341942923911⟩), (⟨false, 3315625068480235⟩, ⟨false, 2659907986240129⟩), (⟨false, 3080424406377046⟩, ⟨false, 2415364026221397⟩), (⟨false, 2862538150030709⟩, ⟨false, 2194820408441053⟩), (⟨false, 2660617813124379⟩, ⟨false, 1995727970131574⟩), (⟨false, 2473429155826228⟩, ⟨false, 1815833863125106⟩), (⟨false, 2299239855147280⟩, ⟨false, 1653143663618770⟩), (⟨false, 2137714481555324⟩, ⟨false, 1505888797566538⟩), (⟨false, 1987999924739274⟩, ⟨false, 1372498471192982⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1661, 2048⟩, [⟨false, 854712921184275⟩, ⟨false, 698757494732052⟩, ⟨false, 573734702031953⟩, ⟨false, 472897506497344⟩, ⟨false, 391254947937464⟩, ⟨false, 324890287250648⟩, ⟨false, 270706481474092⟩, ⟨false, 226286170309281⟩, ⟨false, 189712177537779⟩, ⟨false, 159499744378830⟩, ⟨false, 134349220879180⟩, ⟨false, 113351541678578⟩, ⟨false, 95922231162885⟩, ⟨false, 81401980828477⟩, ⟨false, 69263087020428⟩, ⟨false, 59065387949922⟩, ⟨false, 50304692333650⟩, ⟨false, 42959257296639⟩, ⟨false, 36781957370196⟩, ⟨false, 31571075579023⟩]⟩,
      some ⟨⟨1661, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7685590878768948⟩, ⟨false, 7416669150773119⟩, ⟨false, 7165147696651790⟩, ⟨false, 6929643025892508⟩, ⟨false, 6708896060355294⟩, ⟨false, 6501760128829030⟩, ⟨false, 6307190171324230⟩, ⟨false, 6124233027777138⟩, ⟨false, 5952018699068320⟩, ⟨false, 5790765294017804⟩, ⟨false, 5638867387083190⟩, ⟨false, 5495587804286188⟩, ⟨false, 5360317028157347⟩, ⟨false, 5232496465314287⟩, ⟨false, 5111613766396010⟩, ⟨false, 4997198602505500⟩, ⟨false, 4888818851903292⟩, ⟨false, 4786077155499939⟩, ⟨false, 4688607803992901⟩, ⟨false, 4596073923337453⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S15C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S15C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C0.hHi prawitzN20S15C0.c ⟨⟨false, 28311613475943198⟩, ⟨false, 28311613475943200⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C0.highPanels = []))))))
    prawitzN20S15C0_fin

theorem prawitzN20S15C0_ok :
    checkHCellSpec [20] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C0 = true :=
  checkHCellSpec_of_cons prawitzN20S15C0_20To39_ok

private theorem prawitzN20S15C1_jsq :
    cellJsquareDI ⟨261, 200⟩ prawitzN20S15C1.zetaLo = some ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9577, 89600⟩, [(⟨false, 6325248665664820⟩, ⟨false, 89806741477806466⟩), (⟨false, 6492722439089582⟩, ⟨false, 88808554657676927⟩), (⟨false, 6650474926029243⟩, ⟨false, 87833107832432836⟩), (⟨false, 6798970727894408⟩, ⟨false, 86879746206773835⟩), (⟨false, 6938641924452842⟩, ⟨false, 85947842141634052⟩), (⟨false, 7069907548775530⟩, ⟨false, 85036787562021003⟩), (⟨false, 7193167920810247⟩, ⟨false, 84145992230759231⟩), (⟨false, 7308805462013171⟩, ⟨false, 83274959536735275⟩), (⟨false, 7417193735438339⟩, ⟨false, 82423160059439218⟩), (⟨false, 7518679078589985⟩, ⟨false, 81589969832220801⟩), (⟨false, 7613591347700001⟩, ⟨false, 80774870149928650⟩), (⟨false, 7702248955241554⟩, ⟨false, 79977359407101675⟩), (⟨false, 7784955991557487⟩, ⟨false, 79196951062755226⟩), (⟨false, 7862002850671362⟩, ⟨false, 78433172559182910⟩), (⟨false, 7933666829159615⟩, ⟨false, 77685566993641181⟩), (⟨false, 8000212699233894⟩, ⟨false, 76953691646752371⟩), (⟨false, 8061893257133909⟩, ⟨false, 76237117510326920⟩), (⟨false, 8118949847884461⟩, ⟨false, 75535503483400226⟩), (⟨false, 8171612867425649⟩, ⟨false, 74848474138086954⟩), (⟨false, 8220102243082513⟩, ⟨false, 74175543313035780⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C1.lowPanels =
      [some ⟨⟨9577, 89600⟩, ⟨13, 50⟩, [(⟨false, 11180807645438882⟩, ⟨false, 18875265618477609⟩), (⟨false, 10615227520038194⟩, ⟨false, 17416685446462061⟩), (⟨false, 10078127756079067⟩, ⟨false, 16091992385931070⟩), (⟨false, 9568931309092048⟩, ⟨false, 14886473111321029⟩), (⟨false, 9086756872960681⟩, ⟨false, 13787312817291314⟩), (⟨false, 8630529508485256⟩, ⟨false, 12783317274836335⟩), (⟨false, 8199061256546493⟩, ⟨false, 11864679522290072⟩), (⟨false, 7791109215337382⟩, ⟨false, 11022783531680677⟩), (⟨false, 7405416764569790⟩, ⟨false, 10250038569879837⟩), (⟨false, 7040742246239787⟩, ⟨false, 9539739095774689⟩), (⟨false, 6695878362904540⟩, ⟨false, 8885945948537707⟩), (⟨false, 6369155947028226⟩, ⟨false, 8283385327618148⟩), (⟨false, 6059646118816786⟩, ⟨false, 7727362674243463⟩), (⟨false, 5766997630451841⟩, ⟨false, 7213689062727290⟩), (⟨false, 5490108591327851⟩, ⟨false, 6738618118489188⟩), (⟨false, 5227968964324179⟩, ⟨false, 6298791815167424⟩), (⟨false, 4979650639749483⟩, ⟨false, 5891193779106996⟩), (⟨false, 4744298865688444⟩, ⟨false, 5513108956806692⟩), (⟨false, 4521124809569247⟩, ⟨false, 5162088688506570⟩), (⟨false, 4309399069047481⟩, ⟨false, 4835920386209518⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 856119917903162⟩, ⟨false, 696873801208395⟩, ⟨false, 570219181959675⟩, ⟨false, 468857949822841⟩, ⟨false, 387262073574036⟩, ⟨false, 321214215583964⟩, ⟨false, 267468280329367⟩, ⟨false, 223526902066897⟩, ⟨false, 187411215566562⟩, ⟨false, 157629475663793⟩, ⟨false, 132981509585576⟩, ⟨false, 112505537304549⟩, ⟨false, 95434597043569⟩, ⟨false, 81155327020788⟩, ⟨false, 69174442704017⟩, ⟨false, 59093149085455⟩, ⟨false, 50587470682253⟩, ⟨false, 43345992418443⟩, ⟨false, 37137336203537⟩, ⟨false, 31889571586950⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C1.highPanels =
      [some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7354168711854187⟩, ⟨false, 7079788679192476⟩, ⟨false, 6822800102590752⟩, ⟨false, 6581819934102181⟩, ⟨false, 6355589691597591⟩, ⟨false, 6143127642404054⟩, ⟨false, 5943270082898802⟩, ⟨false, 5755026616210241⟩, ⟨false, 5577527272161225⟩, ⟨false, 5410444037719841⟩, ⟨false, 5253230680084284⟩, ⟨false, 5104752844996338⟩, ⟨false, 4964358139867533⟩, ⟨false, 4831420594422533⟩, ⟨false, 4705427236178153⟩, ⟨false, 4585907044571555⟩, ⟨false, 4472427137529801⟩, ⟨false, 4364589328460086⟩, ⟨false, 4262027016171094⟩, ⟨false, 4164402374128486⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨9577, 89600⟩, [(⟨false, 6325248665664820⟩, ⟨false, 89806741477806466⟩), (⟨false, 6492722439089582⟩, ⟨false, 88808554657676927⟩), (⟨false, 6650474926029243⟩, ⟨false, 87833107832432836⟩), (⟨false, 6798970727894408⟩, ⟨false, 86879746206773835⟩), (⟨false, 6938641924452842⟩, ⟨false, 85947842141634052⟩), (⟨false, 7069907548775530⟩, ⟨false, 85036787562021003⟩), (⟨false, 7193167920810247⟩, ⟨false, 84145992230759231⟩), (⟨false, 7308805462013171⟩, ⟨false, 83274959536735275⟩), (⟨false, 7417193735438339⟩, ⟨false, 82423160059439218⟩), (⟨false, 7518679078589985⟩, ⟨false, 81589969832220801⟩), (⟨false, 7613591347700001⟩, ⟨false, 80774870149928650⟩), (⟨false, 7702248955241554⟩, ⟨false, 79977359407101675⟩), (⟨false, 7784955991557487⟩, ⟨false, 79196951062755226⟩), (⟨false, 7862002850671362⟩, ⟨false, 78433172559182910⟩), (⟨false, 7933666829159615⟩, ⟨false, 77685566993641181⟩), (⟨false, 8000212699233894⟩, ⟨false, 76953691646752371⟩), (⟨false, 8061893257133909⟩, ⟨false, 76237117510326920⟩), (⟨false, 8118949847884461⟩, ⟨false, 75535503483400226⟩), (⟨false, 8171612867425649⟩, ⟨false, 74848474138086954⟩), (⟨false, 8220102243082513⟩, ⟨false, 74175543313035780⟩)]⟩,
      some ⟨⟨9577, 89600⟩, ⟨13, 50⟩, [(⟨false, 11180807645438882⟩, ⟨false, 18875265618477609⟩), (⟨false, 10615227520038194⟩, ⟨false, 17416685446462061⟩), (⟨false, 10078127756079067⟩, ⟨false, 16091992385931070⟩), (⟨false, 9568931309092048⟩, ⟨false, 14886473111321029⟩), (⟨false, 9086756872960681⟩, ⟨false, 13787312817291314⟩), (⟨false, 8630529508485256⟩, ⟨false, 12783317274836335⟩), (⟨false, 8199061256546493⟩, ⟨false, 11864679522290072⟩), (⟨false, 7791109215337382⟩, ⟨false, 11022783531680677⟩), (⟨false, 7405416764569790⟩, ⟨false, 10250038569879837⟩), (⟨false, 7040742246239787⟩, ⟨false, 9539739095774689⟩), (⟨false, 6695878362904540⟩, ⟨false, 8885945948537707⟩), (⟨false, 6369155947028226⟩, ⟨false, 8283385327618148⟩), (⟨false, 6059646118816786⟩, ⟨false, 7727362674243463⟩), (⟨false, 5766997630451841⟩, ⟨false, 7213689062727290⟩), (⟨false, 5490108591327851⟩, ⟨false, 6738618118489188⟩), (⟨false, 5227968964324179⟩, ⟨false, 6298791815167424⟩), (⟨false, 4979650639749483⟩, ⟨false, 5891193779106996⟩), (⟨false, 4744298865688444⟩, ⟨false, 5513108956806692⟩), (⟨false, 4521124809569247⟩, ⟨false, 5162088688506570⟩), (⟨false, 4309399069047481⟩, ⟨false, 4835920386209518⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1663, 2048⟩, [⟨false, 856119917903162⟩, ⟨false, 696873801208395⟩, ⟨false, 570219181959675⟩, ⟨false, 468857949822841⟩, ⟨false, 387262073574036⟩, ⟨false, 321214215583964⟩, ⟨false, 267468280329367⟩, ⟨false, 223526902066897⟩, ⟨false, 187411215566562⟩, ⟨false, 157629475663793⟩, ⟨false, 132981509585576⟩, ⟨false, 112505537304549⟩, ⟨false, 95434597043569⟩, ⟨false, 81155327020788⟩, ⟨false, 69174442704017⟩, ⟨false, 59093149085455⟩, ⟨false, 50587470682253⟩, ⟨false, 43345992418443⟩, ⟨false, 37137336203537⟩, ⟨false, 31889571586950⟩]⟩,
      some ⟨⟨1663, 2048⟩, ⟨1023, 1024⟩, [⟨false, 7354168711854187⟩, ⟨false, 7079788679192476⟩, ⟨false, 6822800102590752⟩, ⟨false, 6581819934102181⟩, ⟨false, 6355589691597591⟩, ⟨false, 6143127642404054⟩, ⟨false, 5943270082898802⟩, ⟨false, 5755026616210241⟩, ⟨false, 5577527272161225⟩, ⟨false, 5410444037719841⟩, ⟨false, 5253230680084284⟩, ⟨false, 5104752844996338⟩, ⟨false, 4964358139867533⟩, ⟨false, 4831420594422533⟩, ⟨false, 4705427236178153⟩, ⟨false, 4585907044571555⟩, ⟨false, 4472427137529801⟩, ⟨false, 4364589328460086⟩, ⟨false, 4262027016171094⟩, ⟨false, 4164402374128486⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S15C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S15C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C1.hHi prawitzN20S15C1.c ⟨⟨false, 25485488143535406⟩, ⟨false, 25485488143535407⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C1.highPanels = []))))))
    prawitzN20S15C1_fin

theorem prawitzN20S15C1_ok :
    checkHCellSpec [20] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C1 = true :=
  checkHCellSpec_of_cons prawitzN20S15C1_20To39_ok

private theorem prawitzN20S15C2_jsq :
    cellJsquareDI ⟨261, 200⟩ prawitzN20S15C2.zetaLo = some ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1789, 22400⟩, [(⟨false, 3125904644723126⟩, ⟨false, 75157205694246926⟩), (⟨false, 3239263835382585⟩, ⟨false, 74630809708271990⟩), (⟨false, 3349276546690259⟩, ⟨false, 74111525124161394⟩), (⟨false, 3456035375888918⟩, ⟨false, 73599228831749463⟩), (⟨false, 3559618393912656⟩, ⟨false, 73093806180428798⟩), (⟨false, 3660108284152903⟩, ⟨false, 72595144333252755⟩), (⟨false, 3757585674024736⟩, ⟨false, 72103131077593479⟩), (⟨false, 3852129185131224⟩, ⟨false, 71617731224141556⟩), (⟨false, 3943823529793713⟩, ⟨false, 71138860760139092⟩), (⟨false, 4032740940265700⟩, ⟨false, 70666325680073665⟩), (⟨false, 4118950979991439⟩, ⟨false, 70200022340280866⟩), (⟨false, 4202524838467519⟩, ⟨false, 69739849824374936⟩), (⟨false, 4283531931718149⟩, ⟨false, 69285708416272439⟩), (⟨false, 4362039945573757⟩, ⟨false, 68837499008925611⟩), (⟨false, 4438114877903621⟩, ⟨false, 68395125248302323⟩), (⟨false, 4511821079827661⟩, ⟨false, 67958492517093321⟩), (⟨false, 4583221295932022⟩, ⟨false, 67527507901468634⟩), (⟨false, 4652376703512329⟩, ⟨false, 67102080158495695⟩), (⟨false, 4719346950868047⟩, ⟨false, 66682119684205630⟩), (⟨false, 4784190194670734⟩, ⟨false, 66267541267361312⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C2.lowPanels =
      [some ⟨⟨1789, 22400⟩, ⟨13, 50⟩, [(⟨false, 13819307983442046⟩, ⟨false, 33520390264828697⟩), (⟨false, 13315150653677564⟩, ⟨false, 31589902947657832⟩), (⟨false, 12832657589943710⟩, ⟨false, 29808940310554963⟩), (⟨false, 12371621614721442⟩, ⟨false, 28162257294388745⟩), (⟨false, 11931522469756635⟩, ⟨false, 26636525867512066⟩), (⟨false, 11511635186705125⟩, ⟨false, 25220056424317187⟩), (⟨false, 11111109221369910⟩, ⟨false, 23902563842466328⟩), (⟨false, 10729025632551591⟩, ⟨false, 22674970538381931⟩), (⟨false, 10364437837346550⟩, ⟨false, 21529240239600449⟩), (⟨false, 10016400137731425⟩, ⟨false, 20458237314407863⟩), (⟨false, 9683987192466219⟩, ⟨false, 19455607413052824⟩), (⟨false, 9366306829915170⟩, ⟨false, 18515675920410467⟩), (⟨false, 9061964830330823⟩, ⟨false, 17633361329162600⟩), (⟨false, 8770622574859447⟩, ⟨false, 16804101141095028⟩), (⟨false, 8491873055673400⟩, ⟨false, 16023788312747116⟩), (⟨false, 8224919087278791⟩, ⟨false, 15288716597149688⟩), (⟨false, 7969034646763178⟩, ⟨false, 14595533409312179⟩), (⟨false, 7723556699167961⟩, ⟨false, 13941199070444531⟩), (⟨false, 7487878166825026⟩, ⟨false, 13322951473519139⟩), (⟨false, 7261441853019050⟩, ⟨false, 12738275367911702⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C2.highPanels =
      [some ⟨⟨13, 50⟩, ⟨415, 512⟩, [⟨false, 893599030554070⟩, ⟨false, 730522209775047⟩, ⟨false, 600382649549610⟩, ⟨false, 495883049415757⟩, ⟨false, 411479294965219⟩, ⟨false, 342928914686077⟩, ⟨false, 286963023244339⟩, ⟨false, 241045873581927⟩, ⟨false, 203142715877857⟩, ⟨false, 171725038526980⟩, ⟨false, 145648560554783⟩, ⟨false, 123913532647410⟩, ⟨false, 105725506992325⟩, ⟨false, 90449662048476⟩, ⟨false, 77575768164441⟩, ⟨false, 66691474891377⟩, ⟨false, 57461805660125⟩, ⟨false, 49613313336542⟩, ⟨false, 42921758455795⟩, ⟨false, 37202467197995⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C2.highPanels =
      [some ⟨⟨415, 512⟩, ⟨1023, 1024⟩, [⟨false, 7891209734760197⟩, ⟨false, 7610335248377111⟩, ⟨false, 7346641181199768⟩, ⟨false, 7098807322340399⟩, ⟨false, 6865628224737328⟩, ⟨false, 6646109544982556⟩, ⟨false, 6439226551212937⟩, ⟨false, 6243975375648472⟩, ⟨false, 6059511778478730⟩, ⟨false, 5885062188058121⟩, ⟨false, 5719917261275868⟩, ⟨false, 5563503726169561⟩, ⟨false, 5415248977647094⟩, ⟨false, 5274507554292581⟩, ⟨false, 5140773801574639⟩, ⟨false, 5013582236363055⟩, ⟨false, 4892504010553475⟩, ⟨false, 4777143706460901⟩, ⟨false, 4667136431611241⟩, ⟨false, 4562145183796874⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1789, 22400⟩, [(⟨false, 3125904644723126⟩, ⟨false, 75157205694246926⟩), (⟨false, 3239263835382585⟩, ⟨false, 74630809708271990⟩), (⟨false, 3349276546690259⟩, ⟨false, 74111525124161394⟩), (⟨false, 3456035375888918⟩, ⟨false, 73599228831749463⟩), (⟨false, 3559618393912656⟩, ⟨false, 73093806180428798⟩), (⟨false, 3660108284152903⟩, ⟨false, 72595144333252755⟩), (⟨false, 3757585674024736⟩, ⟨false, 72103131077593479⟩), (⟨false, 3852129185131224⟩, ⟨false, 71617731224141556⟩), (⟨false, 3943823529793713⟩, ⟨false, 71138860760139092⟩), (⟨false, 4032740940265700⟩, ⟨false, 70666325680073665⟩), (⟨false, 4118950979991439⟩, ⟨false, 70200022340280866⟩), (⟨false, 4202524838467519⟩, ⟨false, 69739849824374936⟩), (⟨false, 4283531931718149⟩, ⟨false, 69285708416272439⟩), (⟨false, 4362039945573757⟩, ⟨false, 68837499008925611⟩), (⟨false, 4438114877903621⟩, ⟨false, 68395125248302323⟩), (⟨false, 4511821079827661⟩, ⟨false, 67958492517093321⟩), (⟨false, 4583221295932022⟩, ⟨false, 67527507901468634⟩), (⟨false, 4652376703512329⟩, ⟨false, 67102080158495695⟩), (⟨false, 4719346950868047⟩, ⟨false, 66682119684205630⟩), (⟨false, 4784190194670734⟩, ⟨false, 66267541267361312⟩)]⟩,
      some ⟨⟨1789, 22400⟩, ⟨13, 50⟩, [(⟨false, 13819307983442046⟩, ⟨false, 33520390264828697⟩), (⟨false, 13315150653677564⟩, ⟨false, 31589902947657832⟩), (⟨false, 12832657589943710⟩, ⟨false, 29808940310554963⟩), (⟨false, 12371621614721442⟩, ⟨false, 28162257294388745⟩), (⟨false, 11931522469756635⟩, ⟨false, 26636525867512066⟩), (⟨false, 11511635186705125⟩, ⟨false, 25220056424317187⟩), (⟨false, 11111109221369910⟩, ⟨false, 23902563842466328⟩), (⟨false, 10729025632551591⟩, ⟨false, 22674970538381931⟩), (⟨false, 10364437837346550⟩, ⟨false, 21529240239600449⟩), (⟨false, 10016400137731425⟩, ⟨false, 20458237314407863⟩), (⟨false, 9683987192466219⟩, ⟨false, 19455607413052824⟩), (⟨false, 9366306829915170⟩, ⟨false, 18515675920410467⟩), (⟨false, 9061964830330823⟩, ⟨false, 17633361329162600⟩), (⟨false, 8770622574859447⟩, ⟨false, 16804101141095028⟩), (⟨false, 8491873055673400⟩, ⟨false, 16023788312747116⟩), (⟨false, 8224919087278791⟩, ⟨false, 15288716597149688⟩), (⟨false, 7969034646763178⟩, ⟨false, 14595533409312179⟩), (⟨false, 7723556699167961⟩, ⟨false, 13941199070444531⟩), (⟨false, 7487878166825026⟩, ⟨false, 13322951473519139⟩), (⟨false, 7261441853019050⟩, ⟨false, 12738275367911702⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨415, 512⟩, [⟨false, 893599030554070⟩, ⟨false, 730522209775047⟩, ⟨false, 600382649549610⟩, ⟨false, 495883049415757⟩, ⟨false, 411479294965219⟩, ⟨false, 342928914686077⟩, ⟨false, 286963023244339⟩, ⟨false, 241045873581927⟩, ⟨false, 203142715877857⟩, ⟨false, 171725038526980⟩, ⟨false, 145648560554783⟩, ⟨false, 123913532647410⟩, ⟨false, 105725506992325⟩, ⟨false, 90449662048476⟩, ⟨false, 77575768164441⟩, ⟨false, 66691474891377⟩, ⟨false, 57461805660125⟩, ⟨false, 49613313336542⟩, ⟨false, 42921758455795⟩, ⟨false, 37202467197995⟩]⟩,
      some ⟨⟨415, 512⟩, ⟨1023, 1024⟩, [⟨false, 7891209734760197⟩, ⟨false, 7610335248377111⟩, ⟨false, 7346641181199768⟩, ⟨false, 7098807322340399⟩, ⟨false, 6865628224737328⟩, ⟨false, 6646109544982556⟩, ⟨false, 6439226551212937⟩, ⟨false, 6243975375648472⟩, ⟨false, 6059511778478730⟩, ⟨false, 5885062188058121⟩, ⟨false, 5719917261275868⟩, ⟨false, 5563503726169561⟩, ⟨false, 5415248977647094⟩, ⟨false, 5274507554292581⟩, ⟨false, 5140773801574639⟩, ⟨false, 5013582236363055⟩, ⟨false, 4892504010553475⟩, ⟨false, 4777143706460901⟩, ⟨false, 4667136431611241⟩, ⟨false, 4562145183796874⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S15C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S15C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C2_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C2.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C2.hHi prawitzN20S15C2.c ⟨⟨false, 24018212764577702⟩, ⟨false, 24018212764577703⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C2.highPanels = []))))))
    prawitzN20S15C2_fin

theorem prawitzN20S15C2_ok :
    checkHCellSpec [20] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C2 = true :=
  checkHCellSpec_of_cons prawitzN20S15C2_20To39_ok

private theorem prawitzN20S15C3_jsq :
    cellJsquareDI ⟨261, 200⟩ prawitzN20S15C3.zetaLo = some ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C3_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1789, 22400⟩, [(⟨false, 2973097932646442⟩, ⟨false, 75463503887072303⟩), (⟨false, 3082046482164582⟩, ⟨false, 74948042593189207⟩), (⟨false, 3187878439766414⟩, ⟨false, 74439444984480885⟩), (⟨false, 3290679457694853⟩, ⟨false, 73937509113803476⟩), (⟨false, 3390524039778489⟩, ⟨false, 73442128088750777⟩), (⟨false, 3487483960249747⟩, ⟨false, 72953198126656112⟩), (⟨false, 3581632215490847⟩, ⟨false, 72470615352924615⟩), (⟨false, 3673040038179835⟩, ⟨false, 71994277929044892⟩), (⟨false, 3761776939103256⟩, ⟨false, 71524193256860099⟩), (⟨false, 3847920988128949⟩, ⟨false, 71060217261106240⟩), (⟨false, 3931531099725114⟩, ⟨false, 70602200975148707⟩), (⟨false, 4012670930464150⟩, ⟨false, 70150049709630310⟩), (⟨false, 4091403603809369⟩, ⟨false, 69703671445289165⟩), (⟨false, 4167790715376733⟩, ⟨false, 69262974644730593⟩), (⟨false, 4241892369160150⟩, ⟨false, 68827868735713261⟩), (⟨false, 4313767212906178⟩, ⟨false, 68398265503053538⟩), (⟨false, 4383472472657931⟩, ⟨false, 67974078276205117⟩), (⟨false, 4451063986487678⟩, ⟨false, 67555221900535205⟩), (⟨false, 4516596237437025⟩, ⟨false, 67141612709156209⟩), (⟨false, 4580122385683229⟩, ⟨false, 66733168495301777⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C3_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C3.lowPanels =
      [some ⟨⟨1789, 22400⟩, ⟨13, 50⟩, [(⟨false, 13645398464915759⟩, ⟨false, 34705338135774738⟩), (⟨false, 13159747938410236⟩, ⟨false, 32736906120415942⟩), (⟨false, 12693712940775378⟩, ⟨false, 30919201407776826⟩), (⟨false, 12247353610550244⟩, ⟨false, 29237024362045414⟩), (⟨false, 11820384437249432⟩, ⟨false, 27677061735217008⟩), (⟨false, 11412284651894966⟩, ⟨false, 26227616821319540⟩), (⟨false, 11022380053513031⟩, ⟨false, 24878382089513924⟩), (⟨false, 10649903155084084⟩, ⟨false, 23620247152815913⟩), (⟨false, 10294036927053263⟩, ⟨false, 22445136188188346⟩), (⟨false, 9953946178918116⟩, ⟨false, 21345869953073081⟩), (⟨false, 9628799666269665⟩, ⟨false, 20316048386072323⟩), (⟨false, 9317785277374104⟩, ⟨false, 19349950470238825⟩), (⟨false, 9020120089902349⟩, ⟨false, 18442448604462776⟩), (⟨false, 8735056655992048⟩, ⟨false, 17588935194579865⟩), (⟨false, 8461604106122501⟩, ⟨false, 16785259559589693⟩), (⟨false, 8199170299491142⟩, ⟨false, 16027673564804474⟩), (⟨false, 7947539413797249⟩, ⟨false, 15312784655068103⟩), (⟨false, 7706061902209367⟩, ⟨false, 14637515177340559⟩), (⟨false, 7474143716788980⟩, ⟨false, 13999067061033762⟩), (⟨false, 7251240154907241⟩, ⟨false, 13394891073118101⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C3_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C3.highPanels =
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 472887263851178⟩, ⟨false, 365429315215343⟩, ⟨false, 283505349181191⟩, ⟨false, 220779212234602⟩, ⟨false, 172554563455047⟩, ⟨false, 135332687213944⟩, ⟨false, 106494486096695⟩, ⟨false, 84070336249671⟩, ⟨false, 66528339385686⟩, ⟨false, 52805913344765⟩, ⟨false, 42040742543936⟩, ⟨false, 33566762573816⟩, ⟨false, 26874341674939⟩, ⟨false, 21572336235197⟩, ⟨false, 17359311614306⟩, ⟨false, 14002057421037⟩, ⟨false, 11319470818963⟩, ⟨false, 9170410510232⟩, ⟨false, 7444502362544⟩, ⟨false, 6055149654207⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C3_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C3.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7119677639753619⟩, ⟨false, 6801438733321719⟩, ⟨false, 6507574425060061⟩, ⟨false, 6235656339546396⟩, ⟨false, 5983635420485160⟩, ⟨false, 5749612963764802⟩, ⟨false, 5531806478539021⟩, ⟨false, 5328715896365559⟩, ⟨false, 5139005867409305⟩, ⟨false, 4961485626805952⟩, ⟨false, 4795204194543630⟩, ⟨false, 4639169470241920⟩, ⟨false, 4492461982181437⟩, ⟨false, 4354315200510113⟩, ⟨false, 4224039572511974⟩, ⟨false, 4101013704954184⟩, ⟨false, 3984676648705860⟩, ⟨false, 3874521139480070⟩, ⟨false, 3770169388322213⟩, ⟨false, 3671206122491770⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C3_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C3
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨1789, 22400⟩, [(⟨false, 2973097932646442⟩, ⟨false, 75463503887072303⟩), (⟨false, 3082046482164582⟩, ⟨false, 74948042593189207⟩), (⟨false, 3187878439766414⟩, ⟨false, 74439444984480885⟩), (⟨false, 3290679457694853⟩, ⟨false, 73937509113803476⟩), (⟨false, 3390524039778489⟩, ⟨false, 73442128088750777⟩), (⟨false, 3487483960249747⟩, ⟨false, 72953198126656112⟩), (⟨false, 3581632215490847⟩, ⟨false, 72470615352924615⟩), (⟨false, 3673040038179835⟩, ⟨false, 71994277929044892⟩), (⟨false, 3761776939103256⟩, ⟨false, 71524193256860099⟩), (⟨false, 3847920988128949⟩, ⟨false, 71060217261106240⟩), (⟨false, 3931531099725114⟩, ⟨false, 70602200975148707⟩), (⟨false, 4012670930464150⟩, ⟨false, 70150049709630310⟩), (⟨false, 4091403603809369⟩, ⟨false, 69703671445289165⟩), (⟨false, 4167790715376733⟩, ⟨false, 69262974644730593⟩), (⟨false, 4241892369160150⟩, ⟨false, 68827868735713261⟩), (⟨false, 4313767212906178⟩, ⟨false, 68398265503053538⟩), (⟨false, 4383472472657931⟩, ⟨false, 67974078276205117⟩), (⟨false, 4451063986487678⟩, ⟨false, 67555221900535205⟩), (⟨false, 4516596237437025⟩, ⟨false, 67141612709156209⟩), (⟨false, 4580122385683229⟩, ⟨false, 66733168495301777⟩)]⟩,
      some ⟨⟨1789, 22400⟩, ⟨13, 50⟩, [(⟨false, 13645398464915759⟩, ⟨false, 34705338135774738⟩), (⟨false, 13159747938410236⟩, ⟨false, 32736906120415942⟩), (⟨false, 12693712940775378⟩, ⟨false, 30919201407776826⟩), (⟨false, 12247353610550244⟩, ⟨false, 29237024362045414⟩), (⟨false, 11820384437249432⟩, ⟨false, 27677061735217008⟩), (⟨false, 11412284651894966⟩, ⟨false, 26227616821319540⟩), (⟨false, 11022380053513031⟩, ⟨false, 24878382089513924⟩), (⟨false, 10649903155084084⟩, ⟨false, 23620247152815913⟩), (⟨false, 10294036927053263⟩, ⟨false, 22445136188188346⟩), (⟨false, 9953946178918116⟩, ⟨false, 21345869953073081⟩), (⟨false, 9628799666269665⟩, ⟨false, 20316048386072323⟩), (⟨false, 9317785277374104⟩, ⟨false, 19349950470238825⟩), (⟨false, 9020120089902349⟩, ⟨false, 18442448604462776⟩), (⟨false, 8735056655992048⟩, ⟨false, 17588935194579865⟩), (⟨false, 8461604106122501⟩, ⟨false, 16785259559589693⟩), (⟨false, 8199170299491142⟩, ⟨false, 16027673564804474⟩), (⟨false, 7947539413797249⟩, ⟨false, 15312784655068103⟩), (⟨false, 7706061902209367⟩, ⟨false, 14637515177340559⟩), (⟨false, 7474143716788980⟩, ⟨false, 13999067061033762⟩), (⟨false, 7251240154907241⟩, ⟨false, 13394891073118101⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 472887263851178⟩, ⟨false, 365429315215343⟩, ⟨false, 283505349181191⟩, ⟨false, 220779212234602⟩, ⟨false, 172554563455047⟩, ⟨false, 135332687213944⟩, ⟨false, 106494486096695⟩, ⟨false, 84070336249671⟩, ⟨false, 66528339385686⟩, ⟨false, 52805913344765⟩, ⟨false, 42040742543936⟩, ⟨false, 33566762573816⟩, ⟨false, 26874341674939⟩, ⟨false, 21572336235197⟩, ⟨false, 17359311614306⟩, ⟨false, 14002057421037⟩, ⟨false, 11319470818963⟩, ⟨false, 9170410510232⟩, ⟨false, 7444502362544⟩, ⟨false, 6055149654207⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7119677639753619⟩, ⟨false, 6801438733321719⟩, ⟨false, 6507574425060061⟩, ⟨false, 6235656339546396⟩, ⟨false, 5983635420485160⟩, ⟨false, 5749612963764802⟩, ⟨false, 5531806478539021⟩, ⟨false, 5328715896365559⟩, ⟨false, 5139005867409305⟩, ⟨false, 4961485626805952⟩, ⟨false, 4795204194543630⟩, ⟨false, 4639169470241920⟩, ⟨false, 4492461982181437⟩, ⟨false, 4354315200510113⟩, ⟨false, 4224039572511974⟩, ⟨false, 4101013704954184⟩, ⟨false, 3984676648705860⟩, ⟨false, 3874521139480070⟩, ⟨false, 3770169388322213⟩, ⟨false, 3671206122491770⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S15C3_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C3 = true :=
  checkHCellSpec_of_chunks prawitzN20S15C3_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C3.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C3_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C3.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C3_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C3.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C3.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C3_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C3.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C3_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C3.hHi prawitzN20S15C3.c ⟨⟨false, 23271021896910399⟩, ⟨false, 23271021896910400⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C3.highPanels = []))))))
    prawitzN20S15C3_fin

theorem prawitzN20S15C3_ok :
    checkHCellSpec [20] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C3 = true :=
  checkHCellSpec_of_cons prawitzN20S15C3_20To39_ok

private theorem prawitzN20S15C4_jsq :
    cellJsquareDI ⟨261, 200⟩ prawitzN20S15C4.zetaLo = some ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C4.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11891, 179200⟩, [(⟨false, 1835690074081707⟩, ⟨false, 65711163226224265⟩), (⟨false, 1910224561714109⟩, ⟨false, 65386201727817233⟩), (⟨false, 1983318875418913⟩, ⟨false, 65064250876685690⟩), (⟨false, 2054998042533802⟩, ⟨false, 64745276865683420⟩), (⟨false, 2125286671835845⟩, ⟨false, 64429246304031226⟩), (⟨false, 2194208960433853⟩, ⟨false, 64116127990586183⟩), (⟨false, 2261788700547999⟩, ⟨false, 63805904593347488⟩), (⟨false, 2328049286178616⟩, ⟨false, 63498527817877766⟩), (⟨false, 2393013790182147⟩, ⟨false, 63193965836127332⟩), (⟨false, 2456705435088873⟩, ⟨false, 62892189734666116⟩), (⟨false, 2519145901268938⟩, ⟨false, 62593182614552958⟩), (⟨false, 2580357059231994⟩, ⟨false, 62296897932888445⟩), (⟨false, 2640360729869180⟩, ⟨false, 62003305359734735⟩), (⟨false, 2699178243787043⟩, ⟨false, 61712374937702278⟩), (⟨false, 2756829999199526⟩, ⟨false, 61424081173420090⟩), (⟨false, 2813336440241112⟩, ⟨false, 61138406178769923⟩), (⟨false, 2868717667882115⟩, ⟨false, 60855306350823393⟩), (⟨false, 2922994238064025⟩, ⟨false, 60574753146565684⟩), (⟨false, 2976184919831733⟩, ⟨false, 60296718372573032⟩), (⟨false, 3028308798607772⟩, ⟨false, 60021174246676366⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C4.lowPanels =
      [some ⟨⟨11891, 179200⟩, ⟨7613, 44800⟩, [(⟨false, 10514803983738971⟩, ⟨false, 40803768687954426⟩), (⟨false, 10453265238212111⟩, ⟨false, 39130158640325755⟩), (⟨false, 10374890553209981⟩, ⟨false, 37543543232033336⟩), (⟨false, 10282088801195288⟩, ⟨false, 36038490753318530⟩), (⟨false, 10176995121186476⟩, ⟨false, 34609936159013185⟩), (⟨false, 10061501050495972⟩, ⟨false, 33253181755641530⟩), (⟨false, 9937280887053347⟩, ⟨false, 31963858452920331⟩), (⟨false, 9805813603619479⟩, ⟨false, 30737900580706545⟩), (⟨false, 9668405233106670⟩, ⟨false, 29571522921244446⟩), (⟨false, 9526207127650953⟩, ⟨false, 28461199651221719⟩), (⟨false, 9380232736875998⟩, ⟨false, 27403644840552850⟩), (⟨false, 9231372623735069⟩, ⟨false, 26395794547726996⟩), (⟨false, 9080407900217924⟩, ⟨false, 25434790336405682⟩), (⟨false, 8928022246521446⟩, ⟨false, 24517964095560871⟩), (⟨false, 8774812660499518⟩, ⟨false, 23642824055494051⟩), (⟨false, 8621299069136375⟩, ⟨false, 22807041901249355⟩), (⟨false, 8467932920253981⟩, ⟨false, 22008440893306479⟩), (⟨false, 8315104860511878⟩, ⟨false, 21244984913082973⟩), (⟨false, 8163151594847127⟩, ⟨false, 20514768357755429⟩), (⟨false, 8012362012705919⟩, ⟨false, 19816006815283301⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 2 prawitzN20S15C4.lowPanels =
      [some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4000206554310872⟩, ⟨false, 3640912431449187⟩), (⟨false, 3610615095350873⟩, ⟨false, 3155358894128703⟩), (⟨false, 3255888418026367⟩, ⟨false, 2737366083226850⟩), (⟨false, 2933715807794555⟩, ⟨false, 2377093007785531⟩), (⟨false, 2641716016438592⟩, ⟨false, 2066201191485491⟩), (⟨false, 2377517558782834⟩, ⟨false, 1797614495665452⟩), (⟨false, 2138813730696331⟩, ⟨false, 1565319004195871⟩), (⟨false, 1923398862422112⟩, ⟨false, 1364196030647321⟩), (⟨false, 1729190760116356⟩, ⟨false, 1189882549773507⟩), (⟨false, 1554243089261599⟩, ⟨false, 1038654368699509⟩), (⟨false, 1396750533875295⟩, ⟨false, 907328181252047⟩), (⟨false, 1255048861305792⟩, ⟨false, 793179326270488⟩), (⟨false, 1127611484456149⟩, ⟨false, 693872625562217⟩), (⟨false, 1013043703259665⟩, ⟨false, 607404132149086⟩), (⟨false, 909964160182800⟩, ⟨false, 532051993024828⟩), (⟨false, 816923389623945⟩, ⟨false, 466334937763631⟩), (⟨false, 733493357426446⟩, ⟨false, 408977157135851⟩), (⟨false, 658665496939334⟩, ⟨false, 358878544274875⟩), (⟨false, 591539928061248⟩, ⟨false, 315089442937042⟩), (⟨false, 531313194731698⟩, ⟨false, 276789189552389⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C4.highPanels =
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 487170226726015⟩, ⟨false, 377066515572965⟩, ⟨false, 292997515744264⟩, ⟨false, 228535688465649⟩, ⟨false, 178907924015863⟩, ⟨false, 140551836607345⟩, ⟨false, 110796064381255⟩, ⟨false, 87628439033357⟩, ⟨false, 69478983261523⟩, ⟨false, 55266799371534⟩, ⟨false, 44100775349948⟩, ⟨false, 35270954513952⟩, ⟨false, 28294163581181⟩, ⟨false, 22763879614100⟩, ⟨false, 18365641544893⟩, ⟨false, 14856588256572⟩, ⟨false, 12048419747005⟩, ⟨false, 9794585086458⟩, ⟨false, 7980607133966⟩, ⟨false, 6516745447959⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C4.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7382707049092843⟩, ⟨false, 7059719077356530⟩, ⟨false, 6761171533970819⟩, ⟨false, 6484671518740164⟩, ⟨false, 6228097466996418⟩, ⟨false, 5989747285800904⟩, ⟨false, 5767785040342925⟩, ⟨false, 5560702654006576⟩, ⟨false, 5367167627661812⟩, ⟨false, 5185989056414931⟩, ⟨false, 5016100841538089⟩, ⟨false, 4856699194368206⟩, ⟨false, 4706808406858441⟩, ⟨false, 4565627366914829⟩, ⟨false, 4432459720750191⟩, ⟨false, 4306676930981938⟩, ⟨false, 4187710746305654⟩, ⟨false, 4075046586175311⟩, ⟨false, 3968217722140817⟩, ⟨false, 3866866613904539⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S15C4_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C4
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨11891, 179200⟩, [(⟨false, 1835690074081707⟩, ⟨false, 65711163226224265⟩), (⟨false, 1910224561714109⟩, ⟨false, 65386201727817233⟩), (⟨false, 1983318875418913⟩, ⟨false, 65064250876685690⟩), (⟨false, 2054998042533802⟩, ⟨false, 64745276865683420⟩), (⟨false, 2125286671835845⟩, ⟨false, 64429246304031226⟩), (⟨false, 2194208960433853⟩, ⟨false, 64116127990586183⟩), (⟨false, 2261788700547999⟩, ⟨false, 63805904593347488⟩), (⟨false, 2328049286178616⟩, ⟨false, 63498527817877766⟩), (⟨false, 2393013790182147⟩, ⟨false, 63193965836127332⟩), (⟨false, 2456705435088873⟩, ⟨false, 62892189734666116⟩), (⟨false, 2519145901268938⟩, ⟨false, 62593182614552958⟩), (⟨false, 2580357059231994⟩, ⟨false, 62296897932888445⟩), (⟨false, 2640360729869180⟩, ⟨false, 62003305359734735⟩), (⟨false, 2699178243787043⟩, ⟨false, 61712374937702278⟩), (⟨false, 2756829999199526⟩, ⟨false, 61424081173420090⟩), (⟨false, 2813336440241112⟩, ⟨false, 61138406178769923⟩), (⟨false, 2868717667882115⟩, ⟨false, 60855306350823393⟩), (⟨false, 2922994238064025⟩, ⟨false, 60574753146565684⟩), (⟨false, 2976184919831733⟩, ⟨false, 60296718372573032⟩), (⟨false, 3028308798607772⟩, ⟨false, 60021174246676366⟩)]⟩,
      some ⟨⟨11891, 179200⟩, ⟨7613, 44800⟩, [(⟨false, 10514803983738971⟩, ⟨false, 40803768687954426⟩), (⟨false, 10453265238212111⟩, ⟨false, 39130158640325755⟩), (⟨false, 10374890553209981⟩, ⟨false, 37543543232033336⟩), (⟨false, 10282088801195288⟩, ⟨false, 36038490753318530⟩), (⟨false, 10176995121186476⟩, ⟨false, 34609936159013185⟩), (⟨false, 10061501050495972⟩, ⟨false, 33253181755641530⟩), (⟨false, 9937280887053347⟩, ⟨false, 31963858452920331⟩), (⟨false, 9805813603619479⟩, ⟨false, 30737900580706545⟩), (⟨false, 9668405233106670⟩, ⟨false, 29571522921244446⟩), (⟨false, 9526207127650953⟩, ⟨false, 28461199651221719⟩), (⟨false, 9380232736875998⟩, ⟨false, 27403644840552850⟩), (⟨false, 9231372623735069⟩, ⟨false, 26395794547726996⟩), (⟨false, 9080407900217924⟩, ⟨false, 25434790336405682⟩), (⟨false, 8928022246521446⟩, ⟨false, 24517964095560871⟩), (⟨false, 8774812660499518⟩, ⟨false, 23642824055494051⟩), (⟨false, 8621299069136375⟩, ⟨false, 22807041901249355⟩), (⟨false, 8467932920253981⟩, ⟨false, 22008440893306479⟩), (⟨false, 8315104860511878⟩, ⟨false, 21244984913082973⟩), (⟨false, 8163151594847127⟩, ⟨false, 20514768357755429⟩), (⟨false, 8012362012705919⟩, ⟨false, 19816006815283301⟩)]⟩,
      some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4000206554310872⟩, ⟨false, 3640912431449187⟩), (⟨false, 3610615095350873⟩, ⟨false, 3155358894128703⟩), (⟨false, 3255888418026367⟩, ⟨false, 2737366083226850⟩), (⟨false, 2933715807794555⟩, ⟨false, 2377093007785531⟩), (⟨false, 2641716016438592⟩, ⟨false, 2066201191485491⟩), (⟨false, 2377517558782834⟩, ⟨false, 1797614495665452⟩), (⟨false, 2138813730696331⟩, ⟨false, 1565319004195871⟩), (⟨false, 1923398862422112⟩, ⟨false, 1364196030647321⟩), (⟨false, 1729190760116356⟩, ⟨false, 1189882549773507⟩), (⟨false, 1554243089261599⟩, ⟨false, 1038654368699509⟩), (⟨false, 1396750533875295⟩, ⟨false, 907328181252047⟩), (⟨false, 1255048861305792⟩, ⟨false, 793179326270488⟩), (⟨false, 1127611484456149⟩, ⟨false, 693872625562217⟩), (⟨false, 1013043703259665⟩, ⟨false, 607404132149086⟩), (⟨false, 909964160182800⟩, ⟨false, 532051993024828⟩), (⟨false, 816923389623945⟩, ⟨false, 466334937763631⟩), (⟨false, 733493357426446⟩, ⟨false, 408977157135851⟩), (⟨false, 658665496939334⟩, ⟨false, 358878544274875⟩), (⟨false, 591539928061248⟩, ⟨false, 315089442937042⟩), (⟨false, 531313194731698⟩, ⟨false, 276789189552389⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 487170226726015⟩, ⟨false, 377066515572965⟩, ⟨false, 292997515744264⟩, ⟨false, 228535688465649⟩, ⟨false, 178907924015863⟩, ⟨false, 140551836607345⟩, ⟨false, 110796064381255⟩, ⟨false, 87628439033357⟩, ⟨false, 69478983261523⟩, ⟨false, 55266799371534⟩, ⟨false, 44100775349948⟩, ⟨false, 35270954513952⟩, ⟨false, 28294163581181⟩, ⟨false, 22763879614100⟩, ⟨false, 18365641544893⟩, ⟨false, 14856588256572⟩, ⟨false, 12048419747005⟩, ⟨false, 9794585086458⟩, ⟨false, 7980607133966⟩, ⟨false, 6516745447959⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7382707049092843⟩, ⟨false, 7059719077356530⟩, ⟨false, 6761171533970819⟩, ⟨false, 6484671518740164⟩, ⟨false, 6228097466996418⟩, ⟨false, 5989747285800904⟩, ⟨false, 5767785040342925⟩, ⟨false, 5560702654006576⟩, ⟨false, 5367167627661812⟩, ⟨false, 5185989056414931⟩, ⟨false, 5016100841538089⟩, ⟨false, 4856699194368206⟩, ⟨false, 4706808406858441⟩, ⟨false, 4565627366914829⟩, ⟨false, 4432459720750191⟩, ⟨false, 4306676930981938⟩, ⟨false, 4187710746305654⟩, ⟨false, 4075046586175311⟩, ⟨false, 3968217722140817⟩, ⟨false, 3866866613904539⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S15C4_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C4 = true :=
  checkHCellSpec_of_chunks prawitzN20S15C4_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C4_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C4_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 2 prawitzN20S15C4.lowPanels).trans
      (congr (congrArg List.append prawitzN20S15C4_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S15C4.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 0 prawitzN20S15C4.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C4_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val 1 prawitzN20S15C4.highPanels).trans
      (congr (congrArg List.append prawitzN20S15C4_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ prawitzN20S15C4.hHi prawitzN20S15C4.c ⟨⟨false, 22894038168529634⟩, ⟨false, 22894038168529635⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S15C4.highPanels = []))))))
    prawitzN20S15C4_fin

theorem prawitzN20S15C4_ok :
    checkHCellSpec [20] ⟨257, 200⟩ ⟨261, 200⟩ ⟨904983, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S15C4 = true :=
  checkHCellSpec_of_cons prawitzN20S15C4_20To39_ok

theorem prawitzN20Strip15_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip15 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip15_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip15 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip15_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S15C0, prawitzN20S15C1, prawitzN20S15C2, prawitzN20S15C3, prawitzN20S15C4] at hcell
  cases hcell with
  | head => exact prawitzN20S15C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S15C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S15C2_20To39_ok
      | tail _ hcell =>
        cases hcell with
        | head => exact prawitzN20S15C3_20To39_ok
        | tail _ hcell =>
          cases hcell with
          | head => exact prawitzN20S15C4_20To39_ok
          | tail _ hcell =>
            nomatch hcell

theorem prawitzN20Strip15_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip15 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip15_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip15 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip15_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S15C0, prawitzN20S15C1, prawitzN20S15C2, prawitzN20S15C3, prawitzN20S15C4] at hcell
  cases hcell with
  | head => exact prawitzN20S15C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S15C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S15C2_ok
      | tail _ hcell =>
        cases hcell with
        | head => exact prawitzN20S15C3_ok
        | tail _ hcell =>
          cases hcell with
          | head => exact prawitzN20S15C4_ok
          | tail _ hcell =>
            nomatch hcell

end BerryEsseen
