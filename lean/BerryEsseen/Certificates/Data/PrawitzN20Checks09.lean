module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN20

/-!
# Kernel Verification Slice `PrawitzN20Checks09` for n = 20..39 on [6/5, 19/10]

Verifies strips `prawitzN20Strip16` through `prawitzN20Strip18` (`7` cells,
`362` panels) via modular `16`-panel C++ kernel definitional equality
(`prawitz_kernel_eq_rfl` / `checkHCellSpec_of_chunks`).
-/

@[expose] public section

namespace BerryEsseen

private theorem prawitzN20S16C0_jsq :
    cellJsquareDI ⟨53, 40⟩ prawitzN20S16C0.zetaLo = some ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 13053441837255821⟩, ⟨false, 102878403108835877⟩), (⟨false, 13164158891813518⟩, ⟨false, 101110426375155566⟩), (⟨false, 13253251440232674⟩, ⟨false, 99412537053114505⟩), (⟨false, 13322931576191208⟩, ⟨false, 97781055023583980⟩), (⟨false, 13375197608469390⟩, ⟨false, 96212527219691167⟩), (⟨false, 13411871394328568⟩, ⟨false, 94703706446006379⟩), (⟨false, 13434607408425982⟩, ⟨false, 93251537009203963⟩), (⟨false, 13444907422393173⟩, ⟨false, 91853218741749963⟩), (⟨false, 13444143033447042⟩, ⟨false, 90506069618192619⟩), (⟨false, 13433546664996186⟩, ⟨false, 89207453828727907⟩), (⟨false, 13414234427381255⟩, ⟨false, 87954972102110581⟩), (⟨false, 13387220620299295⟩, ⟨false, 86746364714328153⟩), (⟨false, 13353423386783579⟩, ⟨false, 85579501232895659⟩), (⟨false, 13313673278031951⟩, ⟨false, 84452371781315421⟩), (⟨false, 13268721078343773⟩, ⟨false, 83363081582760440⟩), (⟨false, 13219244952866341⟩, ⟨false, 82309842849854223⟩), (⟨false, 13165856975610385⟩, ⟨false, 81290968128924748⟩), (⟨false, 13109109090386910⟩, ⟨false, 80304938735653552⟩), (⟨false, 13049498552907809⟩, ⟨false, 79350277154119912⟩), (⟨false, 12987472898248463⟩, ⟨false, 78425465629527857⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C0.lowPanels =
      [some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 6459235037192238⟩, ⟨false, 5840243696986958⟩), (⟨false, 5925561348000554⟩, ⟨false, 5153234828649023⟩), (⟨false, 5433314491876010⟩, ⟨false, 4552680625291520⟩), (⟨false, 4980241858871921⟩, ⟨false, 4026889890225100⟩), (⟨false, 4563926737530869⟩, ⟨false, 3565870975931237⟩), (⟨false, 4181893552427943⟩, ⟨false, 3161067335765971⟩), (⟨false, 3831681795489296⟩, ⟨false, 2805136769455075⟩), (⟨false, 3510896645889377⟩, ⟨false, 2491766770306157⟩), (⟨false, 3217242341962091⟩, ⟨false, 2215519756064692⟩), (⟨false, 2947005458666907⟩, ⟨false, 1971703082520156⟩), (⟨false, 2699873853395754⟩, ⟨false, 1756259648563661⟩), (⟨false, 2474356358519799⟩, ⟨false, 1565675643017417⟩), (⟨false, 2268484780588772⟩, ⟨false, 1396902589089853⟩), (⟨false, 2080479685192522⟩, ⟨false, 1247291337461138⟩), (⟨false, 1908730708465066⟩, ⟨false, 1114536064507929⟩), (⟨false, 1751779231581434⟩, ⟨false, 996626664780666⟩), (⟨false, 1608303072680170⟩, ⟨false, 891808200090704⟩), (⟨false, 1477039259957772⟩, ⟨false, 798546292407384⟩), (⟨false, 1356281765600671⟩, ⟨false, 715497533086625⟩), (⟨false, 1245986756165783⟩, ⟨false, 641484133957582⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨1791, 2048⟩, [⟨false, 2910540160228185⟩, ⟨false, 2534007923357981⟩, ⟨false, 2220989643871149⟩, ⟨false, 1958561830506680⟩, ⟨false, 1736627478607505⟩, ⟨false, 1547669634174406⟩, ⟨false, 1385624418981492⟩, ⟨false, 1245708209329488⟩, ⟨false, 1124134142959936⟩, ⟨false, 1017868848297567⟩, ⟨false, 924484346982410⟩, ⟨false, 841936857334013⟩, ⟨false, 768598909709162⟩, ⟨false, 703385483169083⟩, ⟨false, 645158552971074⟩, ⟨false, 592976895810627⟩, ⟨false, 546056098978358⟩, ⟨false, 503711473462926⟩, ⟨false, 465352396000046⟩, ⟨false, 430600822965434⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C0.highPanels =
      [some ⟨⟨1791, 2048⟩, ⟨1023, 1024⟩, [⟨false, 5344570337303570⟩, ⟨false, 5223876948395249⟩, ⟨false, 5107758545772888⟩, ⟨false, 4996021807179964⟩, ⟨false, 4888482228146867⟩, ⟨false, 4784963700565492⟩, ⟨false, 4685298112298411⟩, ⟨false, 4589324966717797⟩, ⟨false, 4497225731277381⟩, ⟨false, 4409335855061280⟩, ⟨false, 4324763995844242⟩, ⟨false, 4243375653114232⟩, ⟨false, 4165042345939854⟩, ⟨false, 4089641330536118⟩, ⟨false, 4017055331613694⟩, ⟨false, 3947172286806950⟩, ⟨false, 3879885103514215⟩, ⟨false, 3815091427519511⟩, ⟨false, 3752693422798962⟩, ⟨false, 3692597561946869⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨3403, 22400⟩, [(⟨false, 13053441837255821⟩, ⟨false, 102878403108835877⟩), (⟨false, 13164158891813518⟩, ⟨false, 101110426375155566⟩), (⟨false, 13253251440232674⟩, ⟨false, 99412537053114505⟩), (⟨false, 13322931576191208⟩, ⟨false, 97781055023583980⟩), (⟨false, 13375197608469390⟩, ⟨false, 96212527219691167⟩), (⟨false, 13411871394328568⟩, ⟨false, 94703706446006379⟩), (⟨false, 13434607408425982⟩, ⟨false, 93251537009203963⟩), (⟨false, 13444907422393173⟩, ⟨false, 91853218741749963⟩), (⟨false, 13444143033447042⟩, ⟨false, 90506069618192619⟩), (⟨false, 13433546664996186⟩, ⟨false, 89207453828727907⟩), (⟨false, 13414234427381255⟩, ⟨false, 87954972102110581⟩), (⟨false, 13387220620299295⟩, ⟨false, 86746364714328153⟩), (⟨false, 13353423386783579⟩, ⟨false, 85579501232895659⟩), (⟨false, 13313673278031951⟩, ⟨false, 84452371781315421⟩), (⟨false, 13268721078343773⟩, ⟨false, 83363081582760440⟩), (⟨false, 13219244952866341⟩, ⟨false, 82309842849854223⟩), (⟨false, 13165856975610385⟩, ⟨false, 81290968128924748⟩), (⟨false, 13109109090386910⟩, ⟨false, 80304938735653552⟩), (⟨false, 13049498552907809⟩, ⟨false, 79350277154119912⟩), (⟨false, 12987472898248463⟩, ⟨false, 78425465629527857⟩)]⟩,
      some ⟨⟨3403, 22400⟩, ⟨13, 50⟩, [(⟨false, 6459235037192238⟩, ⟨false, 5840243696986958⟩), (⟨false, 5925561348000554⟩, ⟨false, 5153234828649023⟩), (⟨false, 5433314491876010⟩, ⟨false, 4552680625291520⟩), (⟨false, 4980241858871921⟩, ⟨false, 4026889890225100⟩), (⟨false, 4563926737530869⟩, ⟨false, 3565870975931237⟩), (⟨false, 4181893552427943⟩, ⟨false, 3161067335765971⟩), (⟨false, 3831681795489296⟩, ⟨false, 2805136769455075⟩), (⟨false, 3510896645889377⟩, ⟨false, 2491766770306157⟩), (⟨false, 3217242341962091⟩, ⟨false, 2215519756064692⟩), (⟨false, 2947005458666907⟩, ⟨false, 1971703082520156⟩), (⟨false, 2699873853395754⟩, ⟨false, 1756259648563661⟩), (⟨false, 2474356358519799⟩, ⟨false, 1565675643017417⟩), (⟨false, 2268484780588772⟩, ⟨false, 1396902589089853⟩), (⟨false, 2080479685192522⟩, ⟨false, 1247291337461138⟩), (⟨false, 1908730708465066⟩, ⟨false, 1114536064507929⟩), (⟨false, 1751779231581434⟩, ⟨false, 996626664780666⟩), (⟨false, 1608303072680170⟩, ⟨false, 891808200090704⟩), (⟨false, 1477039259957772⟩, ⟨false, 798546292407384⟩), (⟨false, 1356281765600671⟩, ⟨false, 715497533086625⟩), (⟨false, 1245986756165783⟩, ⟨false, 641484133957582⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨1791, 2048⟩, [⟨false, 2910540160228185⟩, ⟨false, 2534007923357981⟩, ⟨false, 2220989643871149⟩, ⟨false, 1958561830506680⟩, ⟨false, 1736627478607505⟩, ⟨false, 1547669634174406⟩, ⟨false, 1385624418981492⟩, ⟨false, 1245708209329488⟩, ⟨false, 1124134142959936⟩, ⟨false, 1017868848297567⟩, ⟨false, 924484346982410⟩, ⟨false, 841936857334013⟩, ⟨false, 768598909709162⟩, ⟨false, 703385483169083⟩, ⟨false, 645158552971074⟩, ⟨false, 592976895810627⟩, ⟨false, 546056098978358⟩, ⟨false, 503711473462926⟩, ⟨false, 465352396000046⟩, ⟨false, 430600822965434⟩]⟩,
      some ⟨⟨1791, 2048⟩, ⟨1023, 1024⟩, [⟨false, 5344570337303570⟩, ⟨false, 5223876948395249⟩, ⟨false, 5107758545772888⟩, ⟨false, 4996021807179964⟩, ⟨false, 4888482228146867⟩, ⟨false, 4784963700565492⟩, ⟨false, 4685298112298411⟩, ⟨false, 4589324966717797⟩, ⟨false, 4497225731277381⟩, ⟨false, 4409335855061280⟩, ⟨false, 4324763995844242⟩, ⟨false, 4243375653114232⟩, ⟨false, 4165042345939854⟩, ⟨false, 4089641330536118⟩, ⟨false, 4017055331613694⟩, ⟨false, 3947172286806950⟩, ⟨false, 3879885103514215⟩, ⟨false, 3815091427519511⟩, ⟨false, 3752693422798962⟩, ⟨false, 3692597561946869⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S16C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S16C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S16C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C0.hHi prawitzN20S16C0.c ⟨⟨false, 30330359452877820⟩, ⟨false, 30330359452877821⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S16C0.highPanels = []))))))
    prawitzN20S16C0_fin

theorem prawitzN20S16C0_ok :
    checkHCellSpec [20] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C0 = true :=
  checkHCellSpec_of_cons prawitzN20S16C0_20To39_ok

private theorem prawitzN20S16C1_jsq :
    cellJsquareDI ⟨53, 40⟩ prawitzN20S16C1.zetaLo = some ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9869221875459286⟩, ⟨false, 99915078742048708⟩), (⟨false, 10033233131435250⟩, ⟨false, 98443327099486766⟩), (⟨false, 10180233797680379⟩, ⟨false, 97019062609301707⟩), (⟨false, 10311487515708278⟩, ⟨false, 95640227221422266⟩), (⟨false, 10428162926210787⟩, ⟨false, 94304948019505187⟩), (⟨false, 10531347984276705⟩, ⟨false, 93011440763820218⟩), (⟨false, 10622059082502167⟩, ⟨false, 91758002208657434⟩), (⟨false, 10701242949152845⟩, ⟨false, 90543008175861184⟩), (⟨false, 10769781263218269⟩, ⟨false, 89365016862072230⟩), (⟨false, 10828506149483542⟩, ⟨false, 88222504429000749⟩), (⟨false, 10878173765592269⟩, ⟨false, 87114008090587916⟩), (⟨false, 10919494525176231⟩, ⟨false, 86038181966308219⟩), (⟨false, 10953130437691339⟩, ⟨false, 84993742331987230⟩), (⟨false, 10979697395597964⟩, ⟨false, 83979462453580763⟩), (⟨false, 10999768252030723⟩, ⟨false, 82994170247651904⟩), (⟨false, 11013875697024006⟩, ⟨false, 82036746997311973⟩), (⟨false, 11022514945338281⟩, ⟨false, 81106124002803094⟩), (⟨false, 11026146248093165⟩, ⟨false, 80201280147297146⟩), (⟨false, 11025197239627876⟩, ⟨false, 79321298557753513⟩), (⟨false, 11020065130274712⟩, ⟨false, 78465299585657281⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C1.lowPanels =
      [some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 8553229706874840⟩, ⟨false, 10283930951719106⟩), (⟨false, 7992200643890952⟩, ⟨false, 9273055365696331⟩), (⟨false, 7465548314751043⟩, ⟨false, 8372210549263254⟩), (⟨false, 6972239553118369⟩, ⟨false, 7568051870224915⟩), (⟨false, 6510939546354985⟩, ⟨false, 6849031653416324⟩), (⟨false, 6080127055974862⟩, ⟨false, 6205133845263919⟩), (⟨false, 5678179010766360⟩, ⟨false, 5627650919264093⟩), (⟨false, 5303431874844385⟩, ⟨false, 5108995892554967⟩), (⟨false, 4954225470254496⟩, ⟨false, 4642543581904289⟩), (⟨false, 4628933604501647⟩, ⟨false, 4222496255966711⟩), (⟨false, 4325984828672719⟩, ⟨false, 3843769682573565⟩), (⟨false, 4043875862738024⟩, ⟨false, 3501896259891498⟩), (⟨false, 3780293468475531⟩, ⟨false, 3192942486687315⟩), (⟨false, 3534903606637597⟩, ⟨false, 2913438492490441⟩), (⟨false, 3306650087578099⟩, ⟨false, 2660317731667305⟩), (⟨false, 3094244086714510⟩, ⟨false, 2430865261348332⟩), (⟨false, 2896503967592153⟩, ⟨false, 2222673283998041⟩), (⟨false, 2712344906619620⟩, ⟨false, 2033602851134817⟩), (⟨false, 2540769756058111⟩, ⟨false, 1861750803387780⟩), (⟨false, 2380860959308108⟩, ⟨false, 1705421170327722⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨6909, 8192⟩, [⟨false, 1569697115782791⟩, ⟨false, 1324619981231188⟩, ⟨false, 1123691877910280⟩, ⟨false, 957904983135859⟩, ⟨false, 820292226494416⟩, ⟨false, 705423115529121⟩, ⟨false, 609033429184802⟩, ⟨false, 527743672912164⟩, ⟨false, 458878780709072⟩, ⟨false, 400265206804686⟩, ⟨false, 350188637857378⟩, ⟨false, 307257805842531⟩, ⟨false, 270063965392960⟩, ⟨false, 238002111283017⟩, ⟨false, 210301248738747⟩, ⟨false, 186282047450367⟩, ⟨false, 165385490718454⟩, ⟨false, 147148998977612⟩, ⟨false, 131187756955811⟩, ⟨false, 117162794324697⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C1.highPanels =
      [some ⟨⟨6909, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6296488119888444⟩, ⟨false, 6094838510101473⟩, ⟨false, 5903905316208232⟩, ⟨false, 5723014493611565⟩, ⟨false, 5551538667236648⟩, ⟨false, 5388893723106691⟩, ⟨false, 5234535657005447⟩, ⟨false, 5087957660394362⟩, ⟨false, 4949730102129309⟩, ⟨false, 4818550401009196⟩, ⟨false, 4693894937880783⟩, ⟨false, 4575379613578286⟩, ⟨false, 4462645966097979⟩, ⟨false, 4355359340986328⟩, ⟨false, 4253207197545773⟩, ⟨false, 4155897540515271⟩, ⟨false, 4063157467685714⟩, ⟨false, 3974731824649782⟩, ⟨false, 3890381958566962⟩, ⟨false, 3809884563451961⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨857, 6400⟩, [(⟨false, 9869221875459286⟩, ⟨false, 99915078742048708⟩), (⟨false, 10033233131435250⟩, ⟨false, 98443327099486766⟩), (⟨false, 10180233797680379⟩, ⟨false, 97019062609301707⟩), (⟨false, 10311487515708278⟩, ⟨false, 95640227221422266⟩), (⟨false, 10428162926210787⟩, ⟨false, 94304948019505187⟩), (⟨false, 10531347984276705⟩, ⟨false, 93011440763820218⟩), (⟨false, 10622059082502167⟩, ⟨false, 91758002208657434⟩), (⟨false, 10701242949152845⟩, ⟨false, 90543008175861184⟩), (⟨false, 10769781263218269⟩, ⟨false, 89365016862072230⟩), (⟨false, 10828506149483542⟩, ⟨false, 88222504429000749⟩), (⟨false, 10878173765592269⟩, ⟨false, 87114008090587916⟩), (⟨false, 10919494525176231⟩, ⟨false, 86038181966308219⟩), (⟨false, 10953130437691339⟩, ⟨false, 84993742331987230⟩), (⟨false, 10979697395597964⟩, ⟨false, 83979462453580763⟩), (⟨false, 10999768252030723⟩, ⟨false, 82994170247651904⟩), (⟨false, 11013875697024006⟩, ⟨false, 82036746997311973⟩), (⟨false, 11022514945338281⟩, ⟨false, 81106124002803094⟩), (⟨false, 11026146248093165⟩, ⟨false, 80201280147297146⟩), (⟨false, 11025197239627876⟩, ⟨false, 79321298557753513⟩), (⟨false, 11020065130274712⟩, ⟨false, 78465299585657281⟩)]⟩,
      some ⟨⟨857, 6400⟩, ⟨13, 50⟩, [(⟨false, 8553229706874840⟩, ⟨false, 10283930951719106⟩), (⟨false, 7992200643890952⟩, ⟨false, 9273055365696331⟩), (⟨false, 7465548314751043⟩, ⟨false, 8372210549263254⟩), (⟨false, 6972239553118369⟩, ⟨false, 7568051870224915⟩), (⟨false, 6510939546354985⟩, ⟨false, 6849031653416324⟩), (⟨false, 6080127055974862⟩, ⟨false, 6205133845263919⟩), (⟨false, 5678179010766360⟩, ⟨false, 5627650919264093⟩), (⟨false, 5303431874844385⟩, ⟨false, 5108995892554967⟩), (⟨false, 4954225470254496⟩, ⟨false, 4642543581904289⟩), (⟨false, 4628933604501647⟩, ⟨false, 4222496255966711⟩), (⟨false, 4325984828672719⟩, ⟨false, 3843769682573565⟩), (⟨false, 4043875862738024⟩, ⟨false, 3501896259891498⟩), (⟨false, 3780293468475531⟩, ⟨false, 3192942486687315⟩), (⟨false, 3534903606637597⟩, ⟨false, 2913438492490441⟩), (⟨false, 3306650087578099⟩, ⟨false, 2660317731667305⟩), (⟨false, 3094244086714510⟩, ⟨false, 2430865261348332⟩), (⟨false, 2896503967592153⟩, ⟨false, 2222673283998041⟩), (⟨false, 2712344906619620⟩, ⟨false, 2033602851134817⟩), (⟨false, 2540769756058111⟩, ⟨false, 1861750803387780⟩), (⟨false, 2380860959308108⟩, ⟨false, 1705421170327722⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨6909, 8192⟩, [⟨false, 1569697115782791⟩, ⟨false, 1324619981231188⟩, ⟨false, 1123691877910280⟩, ⟨false, 957904983135859⟩, ⟨false, 820292226494416⟩, ⟨false, 705423115529121⟩, ⟨false, 609033429184802⟩, ⟨false, 527743672912164⟩, ⟨false, 458878780709072⟩, ⟨false, 400265206804686⟩, ⟨false, 350188637857378⟩, ⟨false, 307257805842531⟩, ⟨false, 270063965392960⟩, ⟨false, 238002111283017⟩, ⟨false, 210301248738747⟩, ⟨false, 186282047450367⟩, ⟨false, 165385490718454⟩, ⟨false, 147148998977612⟩, ⟨false, 131187756955811⟩, ⟨false, 117162794324697⟩]⟩,
      some ⟨⟨6909, 8192⟩, ⟨1023, 1024⟩, [⟨false, 6296488119888444⟩, ⟨false, 6094838510101473⟩, ⟨false, 5903905316208232⟩, ⟨false, 5723014493611565⟩, ⟨false, 5551538667236648⟩, ⟨false, 5388893723106691⟩, ⟨false, 5234535657005447⟩, ⟨false, 5087957660394362⟩, ⟨false, 4949730102129309⟩, ⟨false, 4818550401009196⟩, ⟨false, 4693894937880783⟩, ⟨false, 4575379613578286⟩, ⟨false, 4462645966097979⟩, ⟨false, 4355359340986328⟩, ⟨false, 4253207197545773⟩, ⟨false, 4155897540515271⟩, ⟨false, 4063157467685714⟩, ⟨false, 3974731824649782⟩, ⟨false, 3890381958566962⟩, ⟨false, 3809884563451961⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S16C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S16C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S16C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C1.hHi prawitzN20S16C1.c ⟨⟨false, 27346202480770814⟩, ⟨false, 27346202480770816⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S16C1.highPanels = []))))))
    prawitzN20S16C1_fin

theorem prawitzN20S16C1_ok :
    checkHCellSpec [20] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C1 = true :=
  checkHCellSpec_of_cons prawitzN20S16C1_20To39_ok

private theorem prawitzN20S16C2_jsq :
    cellJsquareDI ⟨53, 40⟩ prawitzN20S16C2.zetaLo = some ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨11891, 179200⟩, [(⟨false, 1947081489329890⟩, ⟨false, 65711240909580222⟩), (⟨false, 2026103088049160⟩, ⟨false, 65386283311478304⟩), (⟨false, 2103594038326174⟩, ⟨false, 65064336359418367⟩), (⟨false, 2179580926894541⟩, ⟨false, 64745366246254330⟩), (⟨false, 2254089896088013⟩, ⟨false, 64429339581207132⟩), (⟨false, 2327146651154259⟩, ⟨false, 64116225163133987⟩), (⟨false, 2398776467449080⟩, ⟨false, 63806005660034229⟩), (⟨false, 2469004197513071⟩, ⟨false, 63498632777470618⟩), (⟨false, 2537854357668632⟩, ⟨false, 63194074687393609⟩), (⟨false, 2605351608288237⟩, ⟨false, 62892302476373268⟩), (⟨false, 2671518987662796⟩, ⟨false, 62593299245468572⟩), (⟨false, 2736379730710817⟩, ⟨false, 62297018451780245⟩), (⟨false, 2799957024594566⟩, ⟨false, 62003429765370584⟩), (⟨false, 2862273520424268⟩, ⟨false, 61712503228850172⟩), (⟨false, 2923350895319283⟩, ⟨false, 61424213348848167⟩), (⟨false, 2983210869636764⟩, ⟨false, 61138542237246454⟩), (⟨false, 3041874799344948⟩, ⟨false, 60855446291116788⟩), (⟨false, 3099364528430667⟩, ⟨false, 60574896967444492⟩), (⟨false, 3155699987943118⟩, ⟨false, 60296866072805934⟩), (⟨false, 3210901461078779⟩, ⟨false, 60021325825032185⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C2.lowPanels =
      [some ⟨⟨11891, 179200⟩, ⟨7613, 44800⟩, [(⟨false, 11176616694681264⟩, ⟨false, 40803768687954426⟩), (⟨false, 11112052768774728⟩, ⟨false, 39130158640325755⟩), (⟨false, 11029552242960955⟩, ⟨false, 37543543232033336⟩), (⟨false, 10931673402971395⟩, ⟨false, 36038490753318530⟩), (⟨false, 10820684460692723⟩, ⟨false, 34609936159013185⟩), (⟨false, 10698595452362192⟩, ⟨false, 33253181755641530⟩), (⟨false, 10567186088461987⟩, ⟨false, 31963858452920331⟩), (⟨false, 10428028963431446⟩, ⟨false, 30737900580706545⟩), (⟨false, 10282513229619859⟩, ⟨false, 29571522921244446⟩), (⟨false, 10131863926309957⟩, ⟨false, 28461199651221719⟩), (⟨false, 9977159742482056⟩, ⟨false, 27403644840552850⟩), (⟨false, 9819348917563703⟩, ⟨false, 26395794547726996⟩), (⟨false, 9659263472372706⟩, ⟨false, 25434790336405682⟩), (⟨false, 9497631942793628⟩, ⟨false, 24517964095560871⟩), (⟨false, 9335090771061774⟩, ⟨false, 23642824055494051⟩), (⟨false, 9172194493660365⟩, ⟨false, 22807041901249355⟩), (⟨false, 9009424850584917⟩, ⟨false, 22008440893306479⟩), (⟨false, 8847198927928916⟩, ⟨false, 21244984913082973⟩), (⟨false, 8685876434249937⟩, ⟨false, 20514768357755429⟩), (⟨false, 8525766200852767⟩, ⟨false, 19816006815283301⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 2 prawitzN20S16C2.lowPanels =
      [some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4237060953225918⟩, ⟨false, 3637895516524220⟩), (⟨false, 3824194129275994⟩, ⟨false, 3152419163498731⟩), (⟨false, 3448211781969221⟩, ⟨false, 2734519834838706⟩), (⟨false, 3106689303225695⟩, ⟨false, 2374353160287981⟩), (⟨false, 2797122151336472⟩, ⟨false, 2063577595384081⟩), (⟨false, 2517011675801206⟩, ⟨false, 1795114254801415⟩), (⟨false, 2263924122092663⟩, ⟨false, 1562946796770410⟩), (⟨false, 2035529695867429⟩, ⟨false, 1361954421583526⟩), (⟨false, 1829626923398952⟩, ⟨false, 1187772288397366⟩), (⟨false, 1644156281922996⟩, ⟨false, 1036674667550657⟩), (⟨false, 1477206103908495⟩, ⟨false, 905476973335175⟩), (⟨false, 1327013016145176⟩, ⟨false, 791453499265483⟩), (⟨false, 1191958606182270⟩, ⟨false, 692268232462117⟩), (⟨false, 1069740490567538⟩, ⟨false, 605916578526158⟩), (⟨false, 960091937041925⟩, ⟨false, 530676201670850⟩), (⟨false, 861786489057512⟩, ⟨false, 465065491841879⟩), (⟨false, 773634624154139⟩, ⟨false, 407808423247531⟩), (⟨false, 694574470423671⟩, ⟨false, 357804777006231⟩), (⟨false, 623657524572260⟩, ⟨false, 314104872536454⟩), (⟨false, 560036090272113⟩, ⟨false, 275888094407457⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C2.highPanels =
      [some ⟨⟨13, 50⟩, ⟨3197, 4096⟩, [⟨false, 590701757120441⟩, ⟨false, 462902510334300⟩, ⟨false, 364052841635862⟩, ⟨false, 287474497382183⟩, ⟨false, 227886953014785⟩, ⟨false, 181323263558696⟩, ⟨false, 144788204259674⟩, ⟨false, 116009286838651⟩, ⟨false, 93254343523327⟩, ⟨false, 75190180372249⟩, ⟨false, 60781745048488⟩, ⟨false, 49280793246018⟩, ⟨false, 40070753568042⟩, ⟨false, 32670679530863⟩, ⟨false, 26706048589938⟩, ⟨false, 21883965141744⟩, ⟨false, 17974434511194⟩, ⟨false, 14796150955227⟩, ⟨false, 12205659413317⟩, ⟨false, 10089051528025⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C2.highPanels =
      [some ⟨⟨3197, 4096⟩, ⟨1023, 1024⟩, [⟨false, 8389118785566983⟩, ⟨false, 8052538220092472⟩, ⟨false, 7740345969744373⟩, ⟨false, 7450173021854447⟩, ⟨false, 7180004525881541⟩, ⟨false, 6928039256844676⟩, ⟨false, 6692793007952376⟩, ⟨false, 6472758704616967⟩, ⟨false, 6266579147086406⟩, ⟨false, 6073087651594527⟩, ⟨false, 5891234050083806⟩, ⟨false, 5720071725020362⟩, ⟨false, 5558793571879429⟩, ⟨false, 5406709193713681⟩, ⟨false, 5262996604865794⟩, ⟨false, 5127021679483951⟩, ⟨false, 4998208734826130⟩, ⟨false, 4876034403822644⟩, ⟨false, 4760022208798860⟩, ⟨false, 4649737751176596⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S16C2_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C2
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨11891, 179200⟩, [(⟨false, 1947081489329890⟩, ⟨false, 65711240909580222⟩), (⟨false, 2026103088049160⟩, ⟨false, 65386283311478304⟩), (⟨false, 2103594038326174⟩, ⟨false, 65064336359418367⟩), (⟨false, 2179580926894541⟩, ⟨false, 64745366246254330⟩), (⟨false, 2254089896088013⟩, ⟨false, 64429339581207132⟩), (⟨false, 2327146651154259⟩, ⟨false, 64116225163133987⟩), (⟨false, 2398776467449080⟩, ⟨false, 63806005660034229⟩), (⟨false, 2469004197513071⟩, ⟨false, 63498632777470618⟩), (⟨false, 2537854357668632⟩, ⟨false, 63194074687393609⟩), (⟨false, 2605351608288237⟩, ⟨false, 62892302476373268⟩), (⟨false, 2671518987662796⟩, ⟨false, 62593299245468572⟩), (⟨false, 2736379730710817⟩, ⟨false, 62297018451780245⟩), (⟨false, 2799957024594566⟩, ⟨false, 62003429765370584⟩), (⟨false, 2862273520424268⟩, ⟨false, 61712503228850172⟩), (⟨false, 2923350895319283⟩, ⟨false, 61424213348848167⟩), (⟨false, 2983210869636764⟩, ⟨false, 61138542237246454⟩), (⟨false, 3041874799344948⟩, ⟨false, 60855446291116788⟩), (⟨false, 3099364528430667⟩, ⟨false, 60574896967444492⟩), (⟨false, 3155699987943118⟩, ⟨false, 60296866072805934⟩), (⟨false, 3210901461078779⟩, ⟨false, 60021325825032185⟩)]⟩,
      some ⟨⟨11891, 179200⟩, ⟨7613, 44800⟩, [(⟨false, 11176616694681264⟩, ⟨false, 40803768687954426⟩), (⟨false, 11112052768774728⟩, ⟨false, 39130158640325755⟩), (⟨false, 11029552242960955⟩, ⟨false, 37543543232033336⟩), (⟨false, 10931673402971395⟩, ⟨false, 36038490753318530⟩), (⟨false, 10820684460692723⟩, ⟨false, 34609936159013185⟩), (⟨false, 10698595452362192⟩, ⟨false, 33253181755641530⟩), (⟨false, 10567186088461987⟩, ⟨false, 31963858452920331⟩), (⟨false, 10428028963431446⟩, ⟨false, 30737900580706545⟩), (⟨false, 10282513229619859⟩, ⟨false, 29571522921244446⟩), (⟨false, 10131863926309957⟩, ⟨false, 28461199651221719⟩), (⟨false, 9977159742482056⟩, ⟨false, 27403644840552850⟩), (⟨false, 9819348917563703⟩, ⟨false, 26395794547726996⟩), (⟨false, 9659263472372706⟩, ⟨false, 25434790336405682⟩), (⟨false, 9497631942793628⟩, ⟨false, 24517964095560871⟩), (⟨false, 9335090771061774⟩, ⟨false, 23642824055494051⟩), (⟨false, 9172194493660365⟩, ⟨false, 22807041901249355⟩), (⟨false, 9009424850584917⟩, ⟨false, 22008440893306479⟩), (⟨false, 8847198927928916⟩, ⟨false, 21244984913082973⟩), (⟨false, 8685876434249937⟩, ⟨false, 20514768357755429⟩), (⟨false, 8525766200852767⟩, ⟨false, 19816006815283301⟩)]⟩,
      some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4237060953225918⟩, ⟨false, 3637895516524220⟩), (⟨false, 3824194129275994⟩, ⟨false, 3152419163498731⟩), (⟨false, 3448211781969221⟩, ⟨false, 2734519834838706⟩), (⟨false, 3106689303225695⟩, ⟨false, 2374353160287981⟩), (⟨false, 2797122151336472⟩, ⟨false, 2063577595384081⟩), (⟨false, 2517011675801206⟩, ⟨false, 1795114254801415⟩), (⟨false, 2263924122092663⟩, ⟨false, 1562946796770410⟩), (⟨false, 2035529695867429⟩, ⟨false, 1361954421583526⟩), (⟨false, 1829626923398952⟩, ⟨false, 1187772288397366⟩), (⟨false, 1644156281922996⟩, ⟨false, 1036674667550657⟩), (⟨false, 1477206103908495⟩, ⟨false, 905476973335175⟩), (⟨false, 1327013016145176⟩, ⟨false, 791453499265483⟩), (⟨false, 1191958606182270⟩, ⟨false, 692268232462117⟩), (⟨false, 1069740490567538⟩, ⟨false, 605916578526158⟩), (⟨false, 960091937041925⟩, ⟨false, 530676201670850⟩), (⟨false, 861786489057512⟩, ⟨false, 465065491841879⟩), (⟨false, 773634624154139⟩, ⟨false, 407808423247531⟩), (⟨false, 694574470423671⟩, ⟨false, 357804777006231⟩), (⟨false, 623657524572260⟩, ⟨false, 314104872536454⟩), (⟨false, 560036090272113⟩, ⟨false, 275888094407457⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨3197, 4096⟩, [⟨false, 590701757120441⟩, ⟨false, 462902510334300⟩, ⟨false, 364052841635862⟩, ⟨false, 287474497382183⟩, ⟨false, 227886953014785⟩, ⟨false, 181323263558696⟩, ⟨false, 144788204259674⟩, ⟨false, 116009286838651⟩, ⟨false, 93254343523327⟩, ⟨false, 75190180372249⟩, ⟨false, 60781745048488⟩, ⟨false, 49280793246018⟩, ⟨false, 40070753568042⟩, ⟨false, 32670679530863⟩, ⟨false, 26706048589938⟩, ⟨false, 21883965141744⟩, ⟨false, 17974434511194⟩, ⟨false, 14796150955227⟩, ⟨false, 12205659413317⟩, ⟨false, 10089051528025⟩]⟩,
      some ⟨⟨3197, 4096⟩, ⟨1023, 1024⟩, [⟨false, 8389118785566983⟩, ⟨false, 8052538220092472⟩, ⟨false, 7740345969744373⟩, ⟨false, 7450173021854447⟩, ⟨false, 7180004525881541⟩, ⟨false, 6928039256844676⟩, ⟨false, 6692793007952376⟩, ⟨false, 6472758704616967⟩, ⟨false, 6266579147086406⟩, ⟨false, 6073087651594527⟩, ⟨false, 5891234050083806⟩, ⟨false, 5720071725020362⟩, ⟨false, 5558793571879429⟩, ⟨false, 5406709193713681⟩, ⟨false, 5262996604865794⟩, ⟨false, 5127021679483951⟩, ⟨false, 4998208734826130⟩, ⟨false, 4876034403822644⟩, ⟨false, 4760022208798860⟩, ⟨false, 4649737751176596⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S16C2_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C2 = true :=
  checkHCellSpec_of_chunks prawitzN20S16C2_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C2_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C2_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 2 prawitzN20S16C2.lowPanels).trans
      (congr (congrArg List.append prawitzN20S16C2_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S16C2.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 0 prawitzN20S16C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C2_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val 1 prawitzN20S16C2.highPanels).trans
      (congr (congrArg List.append prawitzN20S16C2_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ prawitzN20S16C2.hHi prawitzN20S16C2.c ⟨⟨false, 25793110178119932⟩, ⟨false, 25793110178119934⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S16C2.highPanels = []))))))
    prawitzN20S16C2_fin

theorem prawitzN20S16C2_ok :
    checkHCellSpec [20] ⟨261, 200⟩ ⟨53, 40⟩ ⟨899199, 1000000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S16C2 = true :=
  checkHCellSpec_of_cons prawitzN20S16C2_20To39_ok

theorem prawitzN20Strip16_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip16 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip16_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip16 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip16_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S16C0, prawitzN20S16C1, prawitzN20S16C2] at hcell
  cases hcell with
  | head => exact prawitzN20S16C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S16C1_20To39_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S16C2_20To39_ok
      | tail _ hcell =>
        nomatch hcell

theorem prawitzN20Strip16_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip16 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip16_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip16 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip16_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S16C0, prawitzN20S16C1, prawitzN20S16C2] at hcell
  cases hcell with
  | head => exact prawitzN20S16C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S16C1_ok
    | tail _ hcell =>
      cases hcell with
      | head => exact prawitzN20S16C2_ok
      | tail _ hcell =>
        nomatch hcell

private theorem prawitzN20S17C0_jsq :
    cellJsquareDI ⟨269, 200⟩ prawitzN20S17C0.zetaLo = some ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7613, 44800⟩, [(⟨false, 15685605912938005⟩, ⟨false, 105368073466758411⟩), (⟨false, 15712495018414501⟩, ⟨false, 103369551565675049⟩), (⟨false, 15717274882986790⟩, ⟨false, 101462695260681951⟩), (⟨false, 15702975981643587⟩, ⟨false, 99641793921497926⟩), (⟨false, 15672266736617469⟩, ⟨false, 97901555869002792⟩), (⟨false, 15627511746587535⟩, ⟨false, 96237069004503333⟩), (⟨false, 15570798746924444⟩, ⟨false, 94643769977943155⟩), (⟨false, 15503969062392421⟩, ⟨false, 93117493312379136⟩), (⟨false, 15428654361218326⟩, ⟨false, 91654320535690710⟩), (⟨false, 15346278406739374⟩, ⟨false, 90250496049719119⟩), (⟨false, 15258091537568596⟩, ⟨false, 88902606407222270⟩), (⟨false, 15165193921665469⟩, ⟨false, 87607473322951555⟩), (⟨false, 15068549088283816⟩, ⟨false, 86362134369070003⟩), (⟨false, 14968999325376627⟩, ⟨false, 85163826049294125⟩), (⟨false, 14867279409430233⟩, ⟨false, 84009970929231129⟩), (⟨false, 14764028844518890⟩, ⟨false, 82898162815956781⟩), (⟨false, 14659802768883321⟩, ⟨false, 81826154028405098⟩), (⟨false, 14555081670763251⟩, ⟨false, 80791918335037676⟩), (⟨false, 14450280040357855⟩, ⟨false, 79793518376088179⟩), (⟨false, 14345754071473034⟩, ⟨false, 78829019751167274⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C0.lowPanels =
      [some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4954276616534381⟩, ⟨false, 3384209930799609⟩), (⟨false, 4483339849120983⟩, ⟨false, 2925955119807605⟩), (⟨false, 4054233676878300⟩, ⟨false, 2532536393620846⟩), (⟨false, 3664079643698119⟩, ⟨false, 2194334047785917⟩), (⟨false, 3309955575748261⟩, ⟨false, 1903227927451914⟩), (⟨false, 2988983578326350⟩, ⟨false, 1652352034270768⟩), (⟨false, 2698388524083855⟩, ⟨false, 1435891132577098⟩), (⟨false, 2435535001016378⟩, ⟨false, 1248911882102869⟩), (⟨false, 2197948702517913⟩, ⟨false, 1087222396855236⟩), (⟨false, 1983326730495995⟩, ⟨false, 947255243855398⟩), (⟨false, 1789540135572197⟩, ⟨false, 825969800715848⟩), (⟨false, 1614631150468328⟩, ⟨false, 720770627419814⟩), (⟨false, 1456806918060246⟩, ⟨false, 629439107325071⟩), (⟨false, 1312678976540211⟩, ⟨false, 550076101291473⟩), (⟨false, 1179643944555705⟩, ⟨false, 481053757870669⟩), (⟨false, 1060542945853800⟩, ⟨false, 420974948613525⟩), (⟨false, 953848662931861⟩, ⟨false, 368639064417971⟩), (⟨false, 858214324876638⟩, ⟨false, 323013127516352⟩), (⟨false, 772449682230331⟩, ⟨false, 283207353139150⟩), (⟨false, 695500688785698⟩, ⟨false, 248454442343705⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨893, 1024⟩, [⟨false, 3238811277375304⟩, ⟨false, 2855602210323250⟩, ⟨false, 2531174345906176⟩, ⟨false, 2254591203304283⟩, ⟨false, 2017158510963150⟩, ⟨false, 1812066459835441⟩, ⟨false, 1634035576874023⟩, ⟨false, 1478634089584035⟩, ⟨false, 1342251363092278⟩, ⟨false, 1221983816587573⟩, ⟨false, 1115514233945729⟩, ⟨false, 1020844330975507⟩, ⟨false, 936316933417987⟩, ⟨false, 860467682077263⟩, ⟨false, 792404487021344⟩, ⟨false, 731124588085349⟩, ⟨false, 675784617531158⟩, ⟨false, 625660170270498⟩, ⟨false, 579995652021661⟩, ⟨false, 538490686832233⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C0.highPanels =
      [some ⟨⟨893, 1024⟩, ⟨1023, 1024⟩, [⟨false, 5917079511059906⟩, ⟨false, 5799048260044689⟩, ⟨false, 5685182904075478⟩, ⟨false, 5575321724122128⟩, ⟨false, 5469309807263632⟩, ⟨false, 5366998746032550⟩, ⟨false, 5268246351704498⟩, ⟨false, 5172916380847245⟩, ⟨false, 5080878274479832⟩, ⟨false, 4992006909226073⟩, ⟨false, 4907029434280283⟩, ⟨false, 4825227220374939⟩, ⟨false, 4746303468239122⟩, ⟨false, 4670151702149782⟩, ⟨false, 4596669829990189⟩, ⟨false, 4525759954019047⟩, ⟨false, 4457328190164878⟩, ⟨false, 4391284495440885⟩, ⟨false, 4327542503095994⟩, ⟨false, 4266019365137043⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨7613, 44800⟩, [(⟨false, 15685605912938005⟩, ⟨false, 105368073466758411⟩), (⟨false, 15712495018414501⟩, ⟨false, 103369551565675049⟩), (⟨false, 15717274882986790⟩, ⟨false, 101462695260681951⟩), (⟨false, 15702975981643587⟩, ⟨false, 99641793921497926⟩), (⟨false, 15672266736617469⟩, ⟨false, 97901555869002792⟩), (⟨false, 15627511746587535⟩, ⟨false, 96237069004503333⟩), (⟨false, 15570798746924444⟩, ⟨false, 94643769977943155⟩), (⟨false, 15503969062392421⟩, ⟨false, 93117493312379136⟩), (⟨false, 15428654361218326⟩, ⟨false, 91654320535690710⟩), (⟨false, 15346278406739374⟩, ⟨false, 90250496049719119⟩), (⟨false, 15258091537568596⟩, ⟨false, 88902606407222270⟩), (⟨false, 15165193921665469⟩, ⟨false, 87607473322951555⟩), (⟨false, 15068549088283816⟩, ⟨false, 86362134369070003⟩), (⟨false, 14968999325376627⟩, ⟨false, 85163826049294125⟩), (⟨false, 14867279409430233⟩, ⟨false, 84009970929231129⟩), (⟨false, 14764028844518890⟩, ⟨false, 82898162815956781⟩), (⟨false, 14659802768883321⟩, ⟨false, 81826154028405098⟩), (⟨false, 14555081670763251⟩, ⟨false, 80791918335037676⟩), (⟨false, 14450280040357855⟩, ⟨false, 79793518376088179⟩), (⟨false, 14345754071473034⟩, ⟨false, 78829019751167274⟩)]⟩,
      some ⟨⟨7613, 44800⟩, ⟨13, 50⟩, [(⟨false, 4954276616534381⟩, ⟨false, 3384209930799609⟩), (⟨false, 4483339849120983⟩, ⟨false, 2925955119807605⟩), (⟨false, 4054233676878300⟩, ⟨false, 2532536393620846⟩), (⟨false, 3664079643698119⟩, ⟨false, 2194334047785917⟩), (⟨false, 3309955575748261⟩, ⟨false, 1903227927451914⟩), (⟨false, 2988983578326350⟩, ⟨false, 1652352034270768⟩), (⟨false, 2698388524083855⟩, ⟨false, 1435891132577098⟩), (⟨false, 2435535001016378⟩, ⟨false, 1248911882102869⟩), (⟨false, 2197948702517913⟩, ⟨false, 1087222396855236⟩), (⟨false, 1983326730495995⟩, ⟨false, 947255243855398⟩), (⟨false, 1789540135572197⟩, ⟨false, 825969800715848⟩), (⟨false, 1614631150468328⟩, ⟨false, 720770627419814⟩), (⟨false, 1456806918060246⟩, ⟨false, 629439107325071⟩), (⟨false, 1312678976540211⟩, ⟨false, 550076101291473⟩), (⟨false, 1179643944555705⟩, ⟨false, 481053757870669⟩), (⟨false, 1060542945853800⟩, ⟨false, 420974948613525⟩), (⟨false, 953848662931861⟩, ⟨false, 368639064417971⟩), (⟨false, 858214324876638⟩, ⟨false, 323013127516352⟩), (⟨false, 772449682230331⟩, ⟨false, 283207353139150⟩), (⟨false, 695500688785698⟩, ⟨false, 248454442343705⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨893, 1024⟩, [⟨false, 3238811277375304⟩, ⟨false, 2855602210323250⟩, ⟨false, 2531174345906176⟩, ⟨false, 2254591203304283⟩, ⟨false, 2017158510963150⟩, ⟨false, 1812066459835441⟩, ⟨false, 1634035576874023⟩, ⟨false, 1478634089584035⟩, ⟨false, 1342251363092278⟩, ⟨false, 1221983816587573⟩, ⟨false, 1115514233945729⟩, ⟨false, 1020844330975507⟩, ⟨false, 936316933417987⟩, ⟨false, 860467682077263⟩, ⟨false, 792404487021344⟩, ⟨false, 731124588085349⟩, ⟨false, 675784617531158⟩, ⟨false, 625660170270498⟩, ⟨false, 579995652021661⟩, ⟨false, 538490686832233⟩]⟩,
      some ⟨⟨893, 1024⟩, ⟨1023, 1024⟩, [⟨false, 5917079511059906⟩, ⟨false, 5799048260044689⟩, ⟨false, 5685182904075478⟩, ⟨false, 5575321724122128⟩, ⟨false, 5469309807263632⟩, ⟨false, 5366998746032550⟩, ⟨false, 5268246351704498⟩, ⟨false, 5172916380847245⟩, ⟨false, 5080878274479832⟩, ⟨false, 4992006909226073⟩, ⟨false, 4907029434280283⟩, ⟨false, 4825227220374939⟩, ⟨false, 4746303468239122⟩, ⟨false, 4670151702149782⟩, ⟨false, 4596669829990189⟩, ⟨false, 4525759954019047⟩, ⟨false, 4457328190164878⟩, ⟨false, 4391284495440885⟩, ⟨false, 4327542503095994⟩, ⟨false, 4266019365137043⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S17C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S17C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S17C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S17C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S17C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S17C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S17C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C0.hHi prawitzN20S17C0.c ⟨⟨false, 32369550119247599⟩, ⟨false, 32369550119247600⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S17C0.highPanels = []))))))
    prawitzN20S17C0_fin

theorem prawitzN20S17C0_ok :
    checkHCellSpec [20] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C0 = true :=
  checkHCellSpec_of_cons prawitzN20S17C0_20To39_ok

private theorem prawitzN20S17C1_jsq :
    cellJsquareDI ⟨269, 200⟩ prawitzN20S17C1.zetaLo = some ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2771, 44800⟩, [(⟨false, 1657411075226803⟩, ⟨false, 62276763528953987⟩), (⟨false, 1727050056977464⟩, ⟨false, 62012633371608196⟩), (⟨false, 1795560445805695⟩, ⟨false, 61750582329624302⟩), (⟨false, 1862958747819832⟩, ⟨false, 61490590627207507⟩), (⟨false, 1929261236389423⟩, ⟨false, 61232638694550125⟩), (⟨false, 1994483955379395⟩, ⟨false, 60976707165569542⟩), (⟨false, 2058642722339469⟩, ⟨false, 60722776875671854⟩), (⟨false, 2121753131649591⟩, ⟨false, 60470828859540888⟩), (⟨false, 2183830557621852⟩, ⟨false, 60220844348952393⟩), (⟨false, 2244890157559603⟩, ⟨false, 59972804770613006⟩), (⟨false, 2304946874774291⟩, ⟨false, 59726696612934593⟩), (⟨false, 2364015441560621⟩, ⟨false, 59482510570277381⟩), (⟨false, 2422110382130634⟩, ⟨false, 59240215635201494⟩), (⟨false, 2479246456659253⟩, ⟨false, 58999793958793892⟩), (⟨false, 2535437795300887⟩, ⟨false, 58761227877498821⟩), (⟨false, 2590697980869904⟩, ⟨false, 58524503620494148⟩), (⟨false, 2645040738234709⟩, ⟨false, 58289615407313636⟩), (⟨false, 2698479598151498⟩, ⟨false, 58056531552131734⟩), (⟨false, 2751028751309730⟩, ⟨false, 57825235087022493⟩), (⟨false, 2802700634560610⟩, ⟨false, 57595709220022309⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C1.lowPanels =
      [some ⟨⟨2771, 44800⟩, ⟨2561, 17920⟩, [(⟨false, 9070536692313463⟩, ⟨false, 40790949076218469⟩), (⟨false, 9139019166202726⟩, ⟨false, 39445332967227491⟩), (⟨false, 9189679300051987⟩, ⟨false, 38153585704269620⟩), (⟨false, 9224071438759832⟩, ⟨false, 36913215058016562⟩), (⟨false, 9243632316821484⟩, ⟨false, 35721840266607845⟩), (⟨false, 9249687920609043⟩, ⟨false, 34577202379914542⟩), (⟨false, 9243463409745339⟩, ⟨false, 33477169406534687⟩), (⟨false, 9226089479850627⟩, ⟨false, 32419718039235783⟩), (⟨false, 9198609077442435⟩, ⟨false, 31402910434607771⟩), (⟨false, 9161984844071018⟩, ⟨false, 30424917410507679⟩), (⟨false, 9117104587381619⟩, ⟨false, 29484001847136251⟩), (⟨false, 9064785917497530⟩, ⟨false, 28578513694174202⟩), (⟨false, 9005782637449610⟩, ⟨false, 27706885089834024⟩), (⟨false, 8940789037524188⟩, ⟨false, 26867626140974385⟩), (⟨false, 8870444309312703⟩, ⟨false, 26059320660754497⟩), (⟨false, 8795336640162050⟩, ⟨false, 25280622221190121⟩), (⟨false, 8716007010885260⟩, ⟨false, 24530250428771241⟩), (⟨false, 8632952717969123⟩, ⟨false, 23806987410058280⟩), (⟨false, 8546630640007189⟩, ⟨false, 23109674494962027⟩), (⟨false, 8457460266684859⟩, ⟨false, 22437209086152010⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_low2 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 2 prawitzN20S17C1.lowPanels =
      [some ⟨⟨2561, 17920⟩, ⟨13, 50⟩, [(⟨false, 7685151853270718⟩, ⟨false, 8614082053123470⟩), (⟨false, 7133963932007818⟩, ⟨false, 7712712712480449⟩), (⟨false, 6618213723639958⟩, ⟨false, 6913753350134370⟩), (⟨false, 6136824284252515⟩, ⟨false, 6204485359149109⟩), (⟨false, 5688400776349884⟩, ⟨false, 5573915185228250⟩), (⟨false, 5271349372374225⟩, ⟨false, 5012520892668429⟩), (⟨false, 4883965372990023⟩, ⟨false, 4512038555935813⟩), (⟨false, 4524497767998158⟩, ⟨false, 4065281872269331⟩), (⟨false, 4191195835015500⟩, ⟨false, 3665989532788650⟩), (⟨false, 3882342100230518⟩, ⟨false, 3308695827723488⟩), (⟨false, 3596274997282743⟩, ⟨false, 2988620732910114⟩), (⟨false, 3331403792541671⟩, ⟨false, 2701576359983617⟩), (⟨false, 3086209723053123⟩, ⟨false, 2443887176448464⟩), (⟨false, 2858128714378781⟩, ⟨false, 2212321834173407⟩), (⟨false, 2647413933259518⟩, ⟨false, 2004034802251960⟩), (⟨false, 2452682185263494⟩, ⟨false, 1816516295999693⟩), (⟨false, 2272668810136825⟩, ⟨false, 1647549239072985⟩), (⟨false, 2106216212036327⟩, ⟨false, 1495172199244054⟩), (⟨false, 1952263723830063⟩, ⟨false, 1357647407581463⟩), (⟨false, 1809838611963369⟩, ⟨false, 1233433111667558⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨739, 1024⟩, [⟨false, 370136894194604⟩, ⟨false, 281044208621255⟩, ⟨false, 213957268466418⟩, ⟨false, 163279861580415⟩, ⟨false, 124886286780021⟩, ⟨false, 95720618279584⟩, ⟨false, 73509631758186⟩, ⟨false, 56555733570267⟩, ⟨false, 43586664592611⟩, ⟨false, 33645794840938⟩, ⟨false, 26009314649384⟩, ⟨false, 20134487348196⟩, ⟨false, 15603779973021⟩, ⟨false, 12086002253420⟩, ⟨false, 9375250757422⟩, ⟨false, 7282758484331⟩, ⟨false, 5664849505534⟩, ⟨false, 4411933211917⟩, ⟨false, 3440234246002⟩, ⟨false, 2685577978570⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C1.highPanels =
      [some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8099567155484327⟩, ⟨false, 7721921046234445⟩, ⟨false, 7377238280818195⟩, ⟨false, 7061485314654583⟩, ⟨false, 6771311978710511⟩, ⟨false, 6503840373045917⟩, ⟨false, 6256705134594086⟩, ⟨false, 6027722463249751⟩, ⟨false, 5814954017094724⟩, ⟨false, 5616773690914488⟩, ⟨false, 5431759206722021⟩, ⟨false, 5258662334989870⟩, ⟨false, 5096407875523626⟩, ⟨false, 4944154220633909⟩, ⟨false, 4800894118672946⟩, ⟨false, 4665862558866519⟩, ⟨false, 4538377565872233⟩, ⟨false, 4417829463976917⟩, ⟨false, 4303671721665673⟩, ⟨false, 4195413120093469⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S17C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨2771, 44800⟩, [(⟨false, 1657411075226803⟩, ⟨false, 62276763528953987⟩), (⟨false, 1727050056977464⟩, ⟨false, 62012633371608196⟩), (⟨false, 1795560445805695⟩, ⟨false, 61750582329624302⟩), (⟨false, 1862958747819832⟩, ⟨false, 61490590627207507⟩), (⟨false, 1929261236389423⟩, ⟨false, 61232638694550125⟩), (⟨false, 1994483955379395⟩, ⟨false, 60976707165569542⟩), (⟨false, 2058642722339469⟩, ⟨false, 60722776875671854⟩), (⟨false, 2121753131649591⟩, ⟨false, 60470828859540888⟩), (⟨false, 2183830557621852⟩, ⟨false, 60220844348952393⟩), (⟨false, 2244890157559603⟩, ⟨false, 59972804770613006⟩), (⟨false, 2304946874774291⟩, ⟨false, 59726696612934593⟩), (⟨false, 2364015441560621⟩, ⟨false, 59482510570277381⟩), (⟨false, 2422110382130634⟩, ⟨false, 59240215635201494⟩), (⟨false, 2479246456659253⟩, ⟨false, 58999793958793892⟩), (⟨false, 2535437795300887⟩, ⟨false, 58761227877498821⟩), (⟨false, 2590697980869904⟩, ⟨false, 58524503620494148⟩), (⟨false, 2645040738234709⟩, ⟨false, 58289615407313636⟩), (⟨false, 2698479598151498⟩, ⟨false, 58056531552131734⟩), (⟨false, 2751028751309730⟩, ⟨false, 57825235087022493⟩), (⟨false, 2802700634560610⟩, ⟨false, 57595709220022309⟩)]⟩,
      some ⟨⟨2771, 44800⟩, ⟨2561, 17920⟩, [(⟨false, 9070536692313463⟩, ⟨false, 40790949076218469⟩), (⟨false, 9139019166202726⟩, ⟨false, 39445332967227491⟩), (⟨false, 9189679300051987⟩, ⟨false, 38153585704269620⟩), (⟨false, 9224071438759832⟩, ⟨false, 36913215058016562⟩), (⟨false, 9243632316821484⟩, ⟨false, 35721840266607845⟩), (⟨false, 9249687920609043⟩, ⟨false, 34577202379914542⟩), (⟨false, 9243463409745339⟩, ⟨false, 33477169406534687⟩), (⟨false, 9226089479850627⟩, ⟨false, 32419718039235783⟩), (⟨false, 9198609077442435⟩, ⟨false, 31402910434607771⟩), (⟨false, 9161984844071018⟩, ⟨false, 30424917410507679⟩), (⟨false, 9117104587381619⟩, ⟨false, 29484001847136251⟩), (⟨false, 9064785917497530⟩, ⟨false, 28578513694174202⟩), (⟨false, 9005782637449610⟩, ⟨false, 27706885089834024⟩), (⟨false, 8940789037524188⟩, ⟨false, 26867626140974385⟩), (⟨false, 8870444309312703⟩, ⟨false, 26059320660754497⟩), (⟨false, 8795336640162050⟩, ⟨false, 25280622221190121⟩), (⟨false, 8716007010885260⟩, ⟨false, 24530250428771241⟩), (⟨false, 8632952717969123⟩, ⟨false, 23806987410058280⟩), (⟨false, 8546630640007189⟩, ⟨false, 23109674494962027⟩), (⟨false, 8457460266684859⟩, ⟨false, 22437209086152010⟩)]⟩,
      some ⟨⟨2561, 17920⟩, ⟨13, 50⟩, [(⟨false, 7685151853270718⟩, ⟨false, 8614082053123470⟩), (⟨false, 7133963932007818⟩, ⟨false, 7712712712480449⟩), (⟨false, 6618213723639958⟩, ⟨false, 6913753350134370⟩), (⟨false, 6136824284252515⟩, ⟨false, 6204485359149109⟩), (⟨false, 5688400776349884⟩, ⟨false, 5573915185228250⟩), (⟨false, 5271349372374225⟩, ⟨false, 5012520892668429⟩), (⟨false, 4883965372990023⟩, ⟨false, 4512038555935813⟩), (⟨false, 4524497767998158⟩, ⟨false, 4065281872269331⟩), (⟨false, 4191195835015500⟩, ⟨false, 3665989532788650⟩), (⟨false, 3882342100230518⟩, ⟨false, 3308695827723488⟩), (⟨false, 3596274997282743⟩, ⟨false, 2988620732910114⟩), (⟨false, 3331403792541671⟩, ⟨false, 2701576359983617⟩), (⟨false, 3086209723053123⟩, ⟨false, 2443887176448464⟩), (⟨false, 2858128714378781⟩, ⟨false, 2212321834173407⟩), (⟨false, 2647413933259518⟩, ⟨false, 2004034802251960⟩), (⟨false, 2452682185263494⟩, ⟨false, 1816516295999693⟩), (⟨false, 2272668810136825⟩, ⟨false, 1647549239072985⟩), (⟨false, 2106216212036327⟩, ⟨false, 1495172199244054⟩), (⟨false, 1952263723830063⟩, ⟨false, 1357647407581463⟩), (⟨false, 1809838611963369⟩, ⟨false, 1233433111667558⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨739, 1024⟩, [⟨false, 370136894194604⟩, ⟨false, 281044208621255⟩, ⟨false, 213957268466418⟩, ⟨false, 163279861580415⟩, ⟨false, 124886286780021⟩, ⟨false, 95720618279584⟩, ⟨false, 73509631758186⟩, ⟨false, 56555733570267⟩, ⟨false, 43586664592611⟩, ⟨false, 33645794840938⟩, ⟨false, 26009314649384⟩, ⟨false, 20134487348196⟩, ⟨false, 15603779973021⟩, ⟨false, 12086002253420⟩, ⟨false, 9375250757422⟩, ⟨false, 7282758484331⟩, ⟨false, 5664849505534⟩, ⟨false, 4411933211917⟩, ⟨false, 3440234246002⟩, ⟨false, 2685577978570⟩]⟩,
      some ⟨⟨739, 1024⟩, ⟨1023, 1024⟩, [⟨false, 8099567155484327⟩, ⟨false, 7721921046234445⟩, ⟨false, 7377238280818195⟩, ⟨false, 7061485314654583⟩, ⟨false, 6771311978710511⟩, ⟨false, 6503840373045917⟩, ⟨false, 6256705134594086⟩, ⟨false, 6027722463249751⟩, ⟨false, 5814954017094724⟩, ⟨false, 5616773690914488⟩, ⟨false, 5431759206722021⟩, ⟨false, 5258662334989870⟩, ⟨false, 5096407875523626⟩, ⟨false, 4944154220633909⟩, ⟨false, 4800894118672946⟩, ⟨false, 4665862558866519⟩, ⟨false, 4538377565872233⟩, ⟨false, 4417829463976917⟩, ⟨false, 4303671721665673⟩, ⟨false, 4195413120093469⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S17C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S17C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S17C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S17C1_low1)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 2 prawitzN20S17C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S17C1_low2)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 3 prawitzN20S17C1.lowPanels = []))))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 0 prawitzN20S17C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S17C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val 1 prawitzN20S17C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S17C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ prawitzN20S17C1.hHi prawitzN20S17C1.c ⟨⟨false, 29230394670445346⟩, ⟨false, 29230394670445348⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S17C1.highPanels = []))))))
    prawitzN20S17C1_fin

theorem prawitzN20S17C1_ok :
    checkHCellSpec [20] ⟨53, 40⟩ ⟨269, 200⟩ ⟨223367, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S17C1 = true :=
  checkHCellSpec_of_cons prawitzN20S17C1_20To39_ok

theorem prawitzN20Strip17_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip17 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip17_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip17 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip17_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S17C0, prawitzN20S17C1] at hcell
  cases hcell with
  | head => exact prawitzN20S17C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S17C1_20To39_ok
    | tail _ hcell =>
      nomatch hcell

theorem prawitzN20Strip17_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip17 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip17_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip17 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip17_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S17C0, prawitzN20S17C1] at hcell
  cases hcell with
  | head => exact prawitzN20S17C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S17C1_ok
    | tail _ hcell =>
      nomatch hcell

private theorem prawitzN20S18C0_jsq :
    cellJsquareDI ⟨273, 200⟩ prawitzN20S18C0.zetaLo = some ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C0_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨563, 3200⟩, [(⟨false, 16643333204861430⟩, ⟨false, 107209651358348328⟩), (⟨false, 16651894797923165⟩, ⟨false, 105146839282584642⟩), (⟨false, 16638004713605169⟩, ⟨false, 103180955259110984⟩), (⟨false, 16604912623888978⟩, ⟨false, 101305714208278590⟩), (⟨false, 16555460822447650⟩, ⟨false, 99515373345408979⟩), (⟨false, 16492155600324942⟩, ⟨false, 97804618605732117⟩), (⟨false, 16417196296233075⟩, ⟨false, 96168521148713248⟩), (⟨false, 16332510496788477⟩, ⟨false, 94602514943285674⟩), (⟨false, 16239785325630076⟩, ⟨false, 93102364827487415⟩), (⟨false, 16140495247502918⟩, ⟨false, 91664329358571933⟩), (⟨false, 16035926767622836⟩, ⟨false, 90284653331779005⟩), (⟨false, 15927200365733598⟩, ⟨false, 88959872582851221⟩), (⟨false, 15815289967713782⟩, ⟨false, 87686832185490219⟩), (⟨false, 15701040224928680⟩, ⟨false, 86462598449245484⟩), (⟨false, 15585200550153297⟩, ⟨false, 85284437583067592⟩), (⟨false, 15468393652743298⟩, ⟨false, 84149801392939150⟩), (⟨false, 15351153535421841⟩, ⟨false, 83056315439411793⟩), (⟨false, 15233944678278230⟩, ⟨false, 82001764473350844⟩), (⟨false, 15117163375938593⟩, ⟨false, 80984080379511958⟩), (⟨false, 15001146103918032⟩, ⟨false, 80001331105793419⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C0_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C0.lowPanels =
      [some ⟨⟨563, 3200⟩, ⟨13, 50⟩, [(⟨false, 4507496511374689⟩, ⟨false, 3019764088457685⟩), (⟨false, 4060446567438332⟩, ⟨false, 2600939339543418⟩), (⟨false, 3654718105442897⟩, ⟨false, 2242584791996020⟩), (⟨false, 3287424160326259⟩, ⟨false, 1935604766558448⟩), (⟨false, 2955617175293142⟩, ⟨false, 1672328625110433⟩), (⟨false, 2656382520466410⟩, ⟨false, 1446278549982028⟩), (⟨false, 2386901927897495⟩, ⟨false, 1251976579108647⟩), (⟨false, 2144494625221127⟩, ⟨false, 1084784037991355⟩), (⟨false, 1926642090979193⟩, ⟨false, 940767742989081⟩), (⟨false, 1730769832792781⟩, ⟨false, 816588356663523⟩), (⟨false, 1552475707379034⟩, ⟨false, 709407097498768⟩), (⟨false, 1393291056067959⟩, ⟨false, 616807677918187⟩), (⟨false, 1251094260156334⟩, ⟨false, 536730894115106⟩), (⟨false, 1124009108093449⟩, ⟨false, 467419741475891⟩), (⟨false, 1010374622533813⟩, ⟨false, 407373298683681⟩), (⟨false, 908718964522803⟩, ⟨false, 355307926860144⟩), (⟨false, 817736789445699⟩, ⟨false, 310124579439496⟩), (⟨false, 736269539002682⟩, ⟨false, 270881223714949⟩), (⟨false, 663288241708414⟩, ⟨false, 236769544158700⟩), (⟨false, 597878465720965⟩, ⟨false, 207095237211651⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C0_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C0.highPanels =
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 5310213239329843⟩, ⟨false, 4806241638917621⟩, ⟨false, 4371500910664041⟩, ⟨false, 3993615193944169⟩, ⟨false, 3659073287510440⟩, ⟨false, 3361039918555618⟩, ⟨false, 3098737888548529⟩, ⟨false, 2866426652089704⟩, ⟨false, 2659473782661733⟩, ⟨false, 2474118496420102⟩, ⟨false, 2307288798254016⟩, ⟨false, 2156459482708171⟩, ⟨false, 2019522541706115⟩, ⟨false, 1894739027470682⟩, ⟨false, 1779956518618758⟩, ⟨false, 1673300372859363⟩, ⟨false, 1575736949847753⟩, ⟨false, 1486218435880305⟩, ⟨false, 1403855425108513⟩, ⟨false, 1327886731916487⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C0_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C0.highPanels =
      [some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3948320789208435⟩, ⟨false, 3908061630731240⟩, ⟨false, 3869365795975854⟩, ⟨false, 3832199557323940⟩, ⟨false, 3796530334817285⟩, ⟨false, 3762326649794267⟩, ⟨false, 3729558080586426⟩, ⟨false, 3698195220179857⟩, ⟨false, 3668209635750667⟩, ⟨false, 3639573829987943⟩, ⟨false, 3612261204121722⟩, ⟨false, 3586246022577329⟩, ⟨false, 3561503379181115⟩, ⟨false, 3538009164846110⟩, ⟨false, 3515740036669503⟩, ⟨false, 3494673388376966⟩, ⟨false, 3474787322051955⟩, ⟨false, 3456060621090961⟩, ⟨false, 3438472724328455⟩, ⟨false, 3422003701277920⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C0_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C0
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨563, 3200⟩, [(⟨false, 16643333204861430⟩, ⟨false, 107209651358348328⟩), (⟨false, 16651894797923165⟩, ⟨false, 105146839282584642⟩), (⟨false, 16638004713605169⟩, ⟨false, 103180955259110984⟩), (⟨false, 16604912623888978⟩, ⟨false, 101305714208278590⟩), (⟨false, 16555460822447650⟩, ⟨false, 99515373345408979⟩), (⟨false, 16492155600324942⟩, ⟨false, 97804618605732117⟩), (⟨false, 16417196296233075⟩, ⟨false, 96168521148713248⟩), (⟨false, 16332510496788477⟩, ⟨false, 94602514943285674⟩), (⟨false, 16239785325630076⟩, ⟨false, 93102364827487415⟩), (⟨false, 16140495247502918⟩, ⟨false, 91664329358571933⟩), (⟨false, 16035926767622836⟩, ⟨false, 90284653331779005⟩), (⟨false, 15927200365733598⟩, ⟨false, 88959872582851221⟩), (⟨false, 15815289967713782⟩, ⟨false, 87686832185490219⟩), (⟨false, 15701040224928680⟩, ⟨false, 86462598449245484⟩), (⟨false, 15585200550153297⟩, ⟨false, 85284437583067592⟩), (⟨false, 15468393652743298⟩, ⟨false, 84149801392939150⟩), (⟨false, 15351153535421841⟩, ⟨false, 83056315439411793⟩), (⟨false, 15233944678278230⟩, ⟨false, 82001764473350844⟩), (⟨false, 15117163375938593⟩, ⟨false, 80984080379511958⟩), (⟨false, 15001146103918032⟩, ⟨false, 80001331105793419⟩)]⟩,
      some ⟨⟨563, 3200⟩, ⟨13, 50⟩, [(⟨false, 4507496511374689⟩, ⟨false, 3019764088457685⟩), (⟨false, 4060446567438332⟩, ⟨false, 2600939339543418⟩), (⟨false, 3654718105442897⟩, ⟨false, 2242584791996020⟩), (⟨false, 3287424160326259⟩, ⟨false, 1935604766558448⟩), (⟨false, 2955617175293142⟩, ⟨false, 1672328625110433⟩), (⟨false, 2656382520466410⟩, ⟨false, 1446278549982028⟩), (⟨false, 2386901927897495⟩, ⟨false, 1251976579108647⟩), (⟨false, 2144494625221127⟩, ⟨false, 1084784037991355⟩), (⟨false, 1926642090979193⟩, ⟨false, 940767742989081⟩), (⟨false, 1730769832792781⟩, ⟨false, 816588356663523⟩), (⟨false, 1552475707379034⟩, ⟨false, 709407097498768⟩), (⟨false, 1393291056067959⟩, ⟨false, 616807677918187⟩), (⟨false, 1251094260156334⟩, ⟨false, 536730894115106⟩), (⟨false, 1124009108093449⟩, ⟨false, 467419741475891⟩), (⟨false, 1010374622533813⟩, ⟨false, 407373298683681⟩), (⟨false, 908718964522803⟩, ⟨false, 355307926860144⟩), (⟨false, 817736789445699⟩, ⟨false, 310124579439496⟩), (⟨false, 736269539002682⟩, ⟨false, 270881223714949⟩), (⟨false, 663288241708414⟩, ⟨false, 236769544158700⟩), (⟨false, 597878465720965⟩, ⟨false, 207095237211651⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨7419, 8192⟩, [⟨false, 5310213239329843⟩, ⟨false, 4806241638917621⟩, ⟨false, 4371500910664041⟩, ⟨false, 3993615193944169⟩, ⟨false, 3659073287510440⟩, ⟨false, 3361039918555618⟩, ⟨false, 3098737888548529⟩, ⟨false, 2866426652089704⟩, ⟨false, 2659473782661733⟩, ⟨false, 2474118496420102⟩, ⟨false, 2307288798254016⟩, ⟨false, 2156459482708171⟩, ⟨false, 2019522541706115⟩, ⟨false, 1894739027470682⟩, ⟨false, 1779956518618758⟩, ⟨false, 1673300372859363⟩, ⟨false, 1575736949847753⟩, ⟨false, 1486218435880305⟩, ⟨false, 1403855425108513⟩, ⟨false, 1327886731916487⟩]⟩,
      some ⟨⟨7419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 3948320789208435⟩, ⟨false, 3908061630731240⟩, ⟨false, 3869365795975854⟩, ⟨false, 3832199557323940⟩, ⟨false, 3796530334817285⟩, ⟨false, 3762326649794267⟩, ⟨false, 3729558080586426⟩, ⟨false, 3698195220179857⟩, ⟨false, 3668209635750667⟩, ⟨false, 3639573829987943⟩, ⟨false, 3612261204121722⟩, ⟨false, 3586246022577329⟩, ⟨false, 3561503379181115⟩, ⟨false, 3538009164846110⟩, ⟨false, 3515740036669503⟩, ⟨false, 3494673388376966⟩, ⟨false, 3474787322051955⟩, ⟨false, 3456060621090961⟩, ⟨false, 3438472724328455⟩, ⟨false, 3422003701277920⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S18C0_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C0 = true :=
  checkHCellSpec_of_chunks prawitzN20S18C0_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S18C0_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C0.lowPanels).trans
      (congr (congrArg List.append prawitzN20S18C0_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S18C0.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S18C0_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C0.highPanels).trans
      (congr (congrArg List.append prawitzN20S18C0_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C0.hHi prawitzN20S18C0.c ⟨⟨false, 34429357568250815⟩, ⟨false, 34429357568250816⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S18C0.highPanels = []))))))
    prawitzN20S18C0_fin

theorem prawitzN20S18C0_ok :
    checkHCellSpec [20] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C0 = true :=
  checkHCellSpec_of_cons prawitzN20S18C0_20To39_ok

private theorem prawitzN20S18C1_jsq :
    cellJsquareDI ⟨273, 200⟩ prawitzN20S18C1.zetaLo = some ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C1_low0 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨877, 8960⟩, [(⟨false, 5214803226869399⟩, ⟨false, 87039425446331083⟩), (⟨false, 5379099566612207⟩, ⟨false, 86249981221403768⟩), (⟨false, 5536454431007497⟩, ⟨false, 85474782893190835⟩), (⟨false, 5687116110840726⟩, ⟨false, 84713629385203814⟩), (⟨false, 5831328441154224⟩, ⟨false, 83966086668957927⟩), (⟨false, 5969326785128034⟩, ⟨false, 83231852076375945⟩), (⟨false, 6101329376685289⟩, ⟨false, 82510630797380158⟩), (⟨false, 6227552456779589⟩, ⟨false, 81802135863048352⟩), (⟨false, 6348204880610475⟩, ⟨false, 81106085175209363⟩), (⟨false, 6463488363987862⟩, ⟨false, 80422204792088662⟩), (⟨false, 6573600587378158⟩, ⟨false, 79750378341227957⟩), (⟨false, 6678736504730369⟩, ⟨false, 79090203152593555⟩), (⟨false, 6779070098679665⟩, ⟨false, 78441422929067936⟩), (⟨false, 6874776929234817⟩, ⟨false, 77803789323465816⟩), (⟨false, 6966026531721705⟩, ⟨false, 77177061109358347⟩), (⟨false, 7052982618262438⟩, ⟨false, 76561001501245032⟩), (⟨false, 7135803272610368⟩, ⟨false, 75955379216726029⟩), (⟨false, 7214641138558207⟩, ⟨false, 75359969185613635⟩), (⟨false, 7289643602129400⟩, ⟨false, 74774551785508106⟩), (⟨false, 7360952967755927⟩, ⟨false, 74198912700934770⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C1_low1 :
    evalLowChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C1.lowPanels =
      [some ⟨⟨877, 8960⟩, ⟨13, 50⟩, [(⟨false, 14018365450491848⟩, ⟨false, 26226747154172648⟩), (⟨false, 13443533561160517⟩, ⟨false, 24478325000539612⟩), (⟨false, 12890296453358139⟩, ⟨false, 22874654935807454⟩), (⟨false, 12359268710565879⟩, ⟨false, 21400911849427298⟩), (⟨false, 11850579049135983⟩, ⟨false, 20044079296756142⟩), (⟨false, 11364004749594699⟩, ⟨false, 18792698733439863⟩), (⟨false, 10899074325127526⟩, ⟨false, 17636656760610290⟩), (⟨false, 10455145522631287⟩, ⟨false, 16567004249308823⟩), (⟨false, 10031464208432925⟩, ⟨false, 15575802246560062⟩), (⟨false, 9627208478167968⟩, ⟨false, 14655990419385241⟩), (⟨false, 9241521378195062⟩, ⟨false, 13801274498929560⟩), (⟨false, 8873534878911356⟩, ⟨false, 13006029771091870⟩), (⟨false, 8522387154733624⟩, ⟨false, 12265218144129565⟩), (⟨false, 8186996120729012⟩, ⟨false, 11574316725314375⟩), (⟨false, 7865915599165223⟩, ⟨false, 10929256172305233⟩), (⟨false, 7559652338285639⟩, ⟨false, 10326367362357409⟩), (⟨false, 7267336168681705⟩, ⟨false, 9762335153554029⟩), (⟨false, 6988164837680839⟩, ⟨false, 9234158204943612⟩), (⟨false, 6721397072821683⟩, ⟨false, 8739113983390218⟩), (⟨false, 6466346538281437⟩, ⟨false, 8274728219523014⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C1_high0 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C1.highPanels =
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 720234214301582⟩, ⟨false, 567448115359445⟩, ⟨false, 448636710928747⟩, ⟨false, 355879837352859⟩, ⟨false, 283192936090346⟩, ⟨false, 226030806554739⟩, ⟨false, 180925058171099⟩, ⟨false, 145217314706918⟩, ⟨false, 116861594862000⟩, ⟨false, 94277064315779⟩, ⟨false, 76237727608399⟩, ⟨false, 61787652007053⟩, ⟨false, 50165932172478⟩, ⟨false, 40801963711157⟩, ⟨false, 33255017542762⟩, ⟨false, 27157592233390⟩, ⟨false, 22219624242391⟩, ⟨false, 18211348942470⟩, ⟨false, 14950632659101⟩, ⟨false, 12292621715679⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C1_high1 :
    evalHighChunk16 [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C1.highPanels =
      [some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7408691961403853⟩, ⟨false, 7080012038624273⟩, ⟨false, 6776055216838394⟩, ⟨false, 6494413129756321⟩, ⟨false, 6232955817439472⟩, ⟨false, 5989859979193564⟩, ⟨false, 5763479989933456⟩, ⟨false, 5552201623525830⟩, ⟨false, 5354678965438385⟩, ⟨false, 5169707757184230⟩, ⟨false, 4996208881586531⟩, ⟨false, 4833261739517989⟩, ⟨false, 4680071132190087⟩, ⟨false, 4535735932865198⟩, ⟨false, 4399549449255107⟩, ⟨false, 4270873586592902⟩, ⟨false, 4149131307674378⟩, ⟨false, 4033799993004626⟩, ⟨false, 3924405587318246⟩, ⟨false, 3820517433695425⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem prawitzN20S18C1_fin :
    checkHCellHeaderAndFinish [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C1
      prawitzDefaultEndNVal prawitzDefaultEndHVal
      [some ⟨⟨1, 1024⟩, ⟨877, 8960⟩, [(⟨false, 5214803226869399⟩, ⟨false, 87039425446331083⟩), (⟨false, 5379099566612207⟩, ⟨false, 86249981221403768⟩), (⟨false, 5536454431007497⟩, ⟨false, 85474782893190835⟩), (⟨false, 5687116110840726⟩, ⟨false, 84713629385203814⟩), (⟨false, 5831328441154224⟩, ⟨false, 83966086668957927⟩), (⟨false, 5969326785128034⟩, ⟨false, 83231852076375945⟩), (⟨false, 6101329376685289⟩, ⟨false, 82510630797380158⟩), (⟨false, 6227552456779589⟩, ⟨false, 81802135863048352⟩), (⟨false, 6348204880610475⟩, ⟨false, 81106085175209363⟩), (⟨false, 6463488363987862⟩, ⟨false, 80422204792088662⟩), (⟨false, 6573600587378158⟩, ⟨false, 79750378341227957⟩), (⟨false, 6678736504730369⟩, ⟨false, 79090203152593555⟩), (⟨false, 6779070098679665⟩, ⟨false, 78441422929067936⟩), (⟨false, 6874776929234817⟩, ⟨false, 77803789323465816⟩), (⟨false, 6966026531721705⟩, ⟨false, 77177061109358347⟩), (⟨false, 7052982618262438⟩, ⟨false, 76561001501245032⟩), (⟨false, 7135803272610368⟩, ⟨false, 75955379216726029⟩), (⟨false, 7214641138558207⟩, ⟨false, 75359969185613635⟩), (⟨false, 7289643602129400⟩, ⟨false, 74774551785508106⟩), (⟨false, 7360952967755927⟩, ⟨false, 74198912700934770⟩)]⟩,
      some ⟨⟨877, 8960⟩, ⟨13, 50⟩, [(⟨false, 14018365450491848⟩, ⟨false, 26226747154172648⟩), (⟨false, 13443533561160517⟩, ⟨false, 24478325000539612⟩), (⟨false, 12890296453358139⟩, ⟨false, 22874654935807454⟩), (⟨false, 12359268710565879⟩, ⟨false, 21400911849427298⟩), (⟨false, 11850579049135983⟩, ⟨false, 20044079296756142⟩), (⟨false, 11364004749594699⟩, ⟨false, 18792698733439863⟩), (⟨false, 10899074325127526⟩, ⟨false, 17636656760610290⟩), (⟨false, 10455145522631287⟩, ⟨false, 16567004249308823⟩), (⟨false, 10031464208432925⟩, ⟨false, 15575802246560062⟩), (⟨false, 9627208478167968⟩, ⟨false, 14655990419385241⟩), (⟨false, 9241521378195062⟩, ⟨false, 13801274498929560⟩), (⟨false, 8873534878911356⟩, ⟨false, 13006029771091870⟩), (⟨false, 8522387154733624⟩, ⟨false, 12265218144129565⟩), (⟨false, 8186996120729012⟩, ⟨false, 11574316725314375⟩), (⟨false, 7865915599165223⟩, ⟨false, 10929256172305233⟩), (⟨false, 7559652338285639⟩, ⟨false, 10326367362357409⟩), (⟨false, 7267336168681705⟩, ⟨false, 9762335153554029⟩), (⟨false, 6988164837680839⟩, ⟨false, 9234158204943612⟩), (⟨false, 6721397072821683⟩, ⟨false, 8739113983390218⟩), (⟨false, 6466346538281437⟩, ⟨false, 8274728219523014⟩)]⟩]
      [some ⟨⟨13, 50⟩, ⟨6399, 8192⟩, [⟨false, 720234214301582⟩, ⟨false, 567448115359445⟩, ⟨false, 448636710928747⟩, ⟨false, 355879837352859⟩, ⟨false, 283192936090346⟩, ⟨false, 226030806554739⟩, ⟨false, 180925058171099⟩, ⟨false, 145217314706918⟩, ⟨false, 116861594862000⟩, ⟨false, 94277064315779⟩, ⟨false, 76237727608399⟩, ⟨false, 61787652007053⟩, ⟨false, 50165932172478⟩, ⟨false, 40801963711157⟩, ⟨false, 33255017542762⟩, ⟨false, 27157592233390⟩, ⟨false, 22219624242391⟩, ⟨false, 18211348942470⟩, ⟨false, 14950632659101⟩, ⟨false, 12292621715679⟩]⟩,
      some ⟨⟨6399, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7408691961403853⟩, ⟨false, 7080012038624273⟩, ⟨false, 6776055216838394⟩, ⟨false, 6494413129756321⟩, ⟨false, 6232955817439472⟩, ⟨false, 5989859979193564⟩, ⟨false, 5763479989933456⟩, ⟨false, 5552201623525830⟩, ⟨false, 5354678965438385⟩, ⟨false, 5169707757184230⟩, ⟨false, 4996208881586531⟩, ⟨false, 4833261739517989⟩, ⟨false, 4680071132190087⟩, ⟨false, 4535735932865198⟩, ⟨false, 4399549449255107⟩, ⟨false, 4270873586592902⟩, ⟨false, 4149131307674378⟩, ⟨false, 4033799993004626⟩, ⟨false, 3924405587318246⟩, ⟨false, 3820517433695425⟩]⟩] = true := by
  prawitz_kernel_rfl

theorem prawitzN20S18C1_20To39_ok :
    checkHCellSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C1 = true :=
  checkHCellSpec_of_chunks prawitzN20S18C1_jsq prawitzProfileA0Checked_eq
    prawitzDefaultEndN_eq prawitzDefaultEndH_eq
    ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S18C1_low0)
        ((evalLowChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C1.lowPanels).trans
      (congr (congrArg List.append prawitzN20S18C1_low1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addLowVec) (lowPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S18C1.lowPanels = []))))))
    ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 0 prawitzN20S18C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S18C1_high0)
        ((evalHighChunks_step [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val 1 prawitzN20S18C1.highPanels).trans
      (congr (congrArg List.append prawitzN20S18C1_high1)
        (pairReduce4_iterDrop16_nil (combPanelSeg addHighVec) (highPanelLeaf [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ⟨273, 200⟩ prawitzN20S18C1.hHi prawitzN20S18C1.c ⟨⟨false, 31138139761455922⟩, ⟨false, 31138139761455923⟩⟩ prawitzProfileA0Val) (rfl : iterDrop16 2 prawitzN20S18C1.highPanels = []))))))
    prawitzN20S18C1_fin

theorem prawitzN20S18C1_ok :
    checkHCellSpec [20] ⟨269, 200⟩ ⟨273, 200⟩ ⟨221947, 250000⟩
      prawitzDefaultEps prawitzFourierTarget prawitzN20S18C1 = true :=
  checkHCellSpec_of_cons prawitzN20S18C1_20To39_ok

theorem prawitzN20Strip18_20To39_header_ok :
    checkRhoStripHeader [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip18 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip18_20To39_ok :
    checkRhoStripSpec [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip18 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip18_20To39_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S18C0, prawitzN20S18C1] at hcell
  cases hcell with
  | head => exact prawitzN20S18C0_20To39_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S18C1_20To39_ok
    | tail _ hcell =>
      nomatch hcell

theorem prawitzN20Strip18_header_ok :
    checkRhoStripHeader [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip18 = true := by
  prawitz_kernel_rfl

theorem prawitzN20Strip18_ok :
    checkRhoStripSpec [20] prawitzDefaultEps prawitzFourierTarget prawitzN20Strip18 = true := by
  refine checkRhoStripSpec_of_cells prawitzN20Strip18_header_ok ?_
  intro cell hcell
  change cell ∈ [prawitzN20S18C0, prawitzN20S18C1] at hcell
  cases hcell with
  | head => exact prawitzN20S18C0_ok
  | tail _ hcell =>
    cases hcell with
    | head => exact prawitzN20S18C1_ok
    | tail _ hcell =>
      nomatch hcell

end BerryEsseen
