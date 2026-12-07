module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `20 ≤ n ≤ 24` on `[9/8, 6/5]` (`R = 3`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N20To24S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17843, 50000⟩
    sWit := ⟨2149, 2500⟩
    tWit := ⟨2149, 2500⟩
    c := ⟨3, 1⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1991, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1991, 102400⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨3537, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3537, 51200⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨4319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4319, 51200⟩, tR := ⟨471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 5120⟩, tR := ⟨5101, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5101, 51200⟩, tR := ⟨1373, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1373, 12800⟩, tR := ⟨5883, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5883, 51200⟩, tR := ⟨3137, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3137, 25600⟩, tR := ⟨1333, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1333, 10240⟩, tR := ⟨441, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨441, 3200⟩, tR := ⟨7447, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7447, 51200⟩, tR := ⟨3919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3919, 25600⟩, tR := ⟨8229, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8229, 51200⟩, tR := ⟨431, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨431, 2560⟩, tR := ⟨9011, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9011, 51200⟩, tR := ⟨4701, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4701, 25600⟩, tR := ⟨9793, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9793, 51200⟩, tR := ⟨1273, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1273, 6400⟩, tR := ⟨423, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨423, 2048⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11539, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11539, 40960⟩, tR := ⟨31071, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31071, 102400⟩, tR := ⟨17759, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17759, 51200⟩, tR := ⟨7993, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7993, 20480⟩, tR := ⟨11103, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11103, 25600⟩, tR := ⟨48859, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨48859, 102400⟩, tR := ⟨26653, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26653, 51200⟩, tR := ⟨57753, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨16139687889, 1099511627776⟩)), .exact) },
      { tL := ⟨57753, 102400⟩, tR := ⟨311, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨27965, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27965, 32768⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨28699, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28699, 32768⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨29433, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29433, 32768⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨30167, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30167, 32768⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨16001, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16001, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S00G0 : SupportHGroupSpec :=
  { hLo := ⟨2772, 3125⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S00G0B0] }

def supCol3N20To24Strip00 : SupportStripSpec :=
  { rhoLo := ⟨9, 8⟩
    rhoHi := ⟨1443, 1280⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨11984201, 12500000⟩
    bRhoHiHi := ⟨958736081, 1000000000⟩
    bRhoLoHi := ⟨479737229, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S00G0] }

def supCol3N20To24S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨36013, 100000⟩
    sWit := ⟨8579, 10000⟩
    tWit := ⟨8579, 10000⟩
    c := ⟨3, 1⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨3537, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3537, 51200⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨4319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4319, 51200⟩, tR := ⟨471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 5120⟩, tR := ⟨5101, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5101, 51200⟩, tR := ⟨1373, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1373, 12800⟩, tR := ⟨5883, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5883, 51200⟩, tR := ⟨3137, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3137, 25600⟩, tR := ⟨1333, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1333, 10240⟩, tR := ⟨441, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨441, 3200⟩, tR := ⟨7447, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7447, 51200⟩, tR := ⟨3919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3919, 25600⟩, tR := ⟨8229, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8229, 51200⟩, tR := ⟨431, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨431, 2560⟩, tR := ⟨9011, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9011, 51200⟩, tR := ⟨4701, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4701, 25600⟩, tR := ⟨9793, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9793, 51200⟩, tR := ⟨1273, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11539, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11539, 40960⟩, tR := ⟨31071, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31071, 102400⟩, tR := ⟨17759, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17759, 51200⟩, tR := ⟨7993, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7993, 20480⟩, tR := ⟨11103, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11103, 25600⟩, tR := ⟨48859, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨48859, 102400⟩, tR := ⟨26653, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26653, 51200⟩, tR := ⟨57753, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨16139687889, 1099511627776⟩)), .exact) },
      { tL := ⟨57753, 102400⟩, tR := ⟨311, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨16001, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16001, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S01G0 : SupportHGroupSpec :=
  { hLo := ⟨2213, 2500⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S01G0B0] }

def supCol3N20To24Strip01 : SupportStripSpec :=
  { rhoLo := ⟨1443, 1280⟩
    rhoHi := ⟨723, 640⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨957998481, 1000000000⟩
    bRhoHiHi := ⟨478999241, 500000000⟩
    bRhoLoHi := ⟨958736081, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S01G0] }

def supCol3N20To24S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18329, 50000⟩
    sWit := ⟨1709, 2000⟩
    tWit := ⟨1709, 2000⟩
    c := ⟨3, 1⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1991, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1991, 102400⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨2773, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2773, 102400⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨3537, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3537, 51200⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨4319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4319, 51200⟩, tR := ⟨471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 5120⟩, tR := ⟨5101, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5101, 51200⟩, tR := ⟨1373, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1373, 12800⟩, tR := ⟨5883, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5883, 51200⟩, tR := ⟨3137, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3137, 25600⟩, tR := ⟨1333, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1333, 10240⟩, tR := ⟨441, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨441, 3200⟩, tR := ⟨7447, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7447, 51200⟩, tR := ⟨3919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3919, 25600⟩, tR := ⟨8229, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8229, 51200⟩, tR := ⟨431, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨431, 2560⟩, tR := ⟨9011, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9011, 51200⟩, tR := ⟨4701, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4701, 25600⟩, tR := ⟨9793, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9793, 51200⟩, tR := ⟨1273, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1273, 6400⟩, tR := ⟨423, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨423, 2048⟩, tR := ⟨5483, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11539, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11539, 40960⟩, tR := ⟨31071, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31071, 102400⟩, tR := ⟨66589, 204800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨66589, 204800⟩, tR := ⟨17759, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17759, 51200⟩, tR := ⟨7993, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7993, 20480⟩, tR := ⟨11103, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11103, 25600⟩, tR := ⟨48859, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨48859, 102400⟩, tR := ⟨26653, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26653, 51200⟩, tR := ⟨57753, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨16139687889, 1099511627776⟩)), .exact) },
      { tL := ⟨57753, 102400⟩, tR := ⟨311, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨27231, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27231, 32768⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨27965, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27965, 32768⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨28699, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28699, 32768⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨29433, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29433, 32768⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨30167, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30167, 32768⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨30901, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30901, 32768⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨31635, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨31635, 32768⟩, tR := ⟨16001, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16001, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S02G0 : SupportHGroupSpec :=
  { hLo := ⟨44077, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S02G0B0] }

def supCol3N20To24Strip02 : SupportStripSpec :=
  { rhoLo := ⟨723, 640⟩
    rhoHi := ⟨363, 320⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨59782851, 62500000⟩
    bRhoHiHi := ⟨956525617, 1000000000⟩
    bRhoLoHi := ⟨478999241, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S02G0] }

def supCol3N20To24S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9323, 25000⟩
    sWit := ⟨8511, 10000⟩
    tWit := ⟨8511, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨3537, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3537, 51200⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨4319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4319, 51200⟩, tR := ⟨471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 5120⟩, tR := ⟨5101, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5101, 51200⟩, tR := ⟨1373, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1373, 12800⟩, tR := ⟨5883, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5883, 51200⟩, tR := ⟨3137, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3137, 25600⟩, tR := ⟨1333, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1333, 10240⟩, tR := ⟨441, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨441, 3200⟩, tR := ⟨7447, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7447, 51200⟩, tR := ⟨3919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3919, 25600⟩, tR := ⟨8229, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8229, 51200⟩, tR := ⟨431, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨431, 2560⟩, tR := ⟨9011, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9011, 51200⟩, tR := ⟨4701, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4701, 25600⟩, tR := ⟨9793, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9793, 51200⟩, tR := ⟨1273, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1273, 6400⟩, tR := ⟨423, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨423, 2048⟩, tR := ⟨5483, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11549, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11549, 40960⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17153365141, 1099511627776⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨2017, 3200⟩, smooth := some (.line, .upper) },
      { tL := ⟨2017, 3200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨13101, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13101, 16384⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨13827, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13827, 16384⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨14553, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14553, 16384⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨15279, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15279, 16384⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨16005, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16005, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S03G0 : SupportHGroupSpec :=
  { hLo := ⟨87791, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S03G0B0] }

def supCol3N20To24Strip03 : SupportStripSpec :=
  { rhoLo := ⟨363, 320⟩
    rhoHi := ⟨729, 640⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨59690991, 62500000⟩
    bRhoHiHi := ⟨955055857, 1000000000⟩
    bRhoLoHi := ⟨956525617, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S03G0] }

def supCol3N20To24S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7583, 20000⟩
    sWit := ⟨4239, 5000⟩
    tWit := ⟨4239, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨3537, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3537, 51200⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨4319, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4319, 51200⟩, tR := ⟨471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 5120⟩, tR := ⟨5101, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5101, 51200⟩, tR := ⟨1373, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1373, 12800⟩, tR := ⟨5883, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5883, 51200⟩, tR := ⟨3137, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11549, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11549, 40960⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨9100531273, 549755813888⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨13083, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13083, 16384⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨13813, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13813, 16384⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨15273, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15273, 16384⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨16003, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16003, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S04G0 : SupportHGroupSpec :=
  { hLo := ⟨87431, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S04G0B0] }

def supCol3N20To24Strip04 : SupportStripSpec :=
  { rhoLo := ⟨729, 640⟩
    rhoHi := ⟨183, 160⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨238397299, 250000000⟩
    bRhoHiHi := ⟨953589197, 1000000000⟩
    bRhoLoHi := ⟨955055857, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S04G0] }

def supCol3N20To24S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1204, 3125⟩
    sWit := ⟨2111, 2500⟩
    tWit := ⟨2111, 2500⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 10240⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11549, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11549, 40960⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨9639907181, 549755813888⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨13083, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13083, 16384⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨13813, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13813, 16384⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨15273, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15273, 16384⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨16003, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16003, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S05G0 : SupportHGroupSpec :=
  { hLo := ⟨43537, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S05G0B0] }

def supCol3N20To24Strip05 : SupportStripSpec :=
  { rhoLo := ⟨183, 160⟩
    rhoHi := ⟨147, 128⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨14876963, 15625000⟩
    bRhoHiHi := ⟨952125633, 1000000000⟩
    bRhoLoHi := ⟨953589197, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S05G0] }

def supCol3N20To24S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9783, 25000⟩
    sWit := ⟨8411, 10000⟩
    tWit := ⟨8411, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨1973, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1973, 51200⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11549, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11549, 40960⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨20389620589, 1099511627776⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S06G0 : SupportHGroupSpec :=
  { hLo := ⟨542, 625⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S06G0B0] }

def supCol3N20To24Strip06 : SupportStripSpec :=
  { rhoLo := ⟨147, 128⟩
    rhoHi := ⟨369, 320⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨950665157, 1000000000⟩
    bRhoHiHi := ⟨475332579, 500000000⟩
    bRhoLoHi := ⟨952125633, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S06G0] }

def supCol3N20To24S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨19863, 50000⟩
    sWit := ⟨8379, 10000⟩
    tWit := ⟨8379, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11549, 40960⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨11549, 40960⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨5382620307, 274877906944⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S07G0 : SupportHGroupSpec :=
  { hLo := ⟨86369, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S07G0B0] }

def supCol3N20To24Strip07 : SupportStripSpec :=
  { rhoLo := ⟨369, 320⟩
    rhoHi := ⟨741, 640⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨474603883, 500000000⟩
    bRhoHiHi := ⟨949207767, 1000000000⟩
    bRhoLoHi := ⟨475332579, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S07G0] }

def supCol3N20To24S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨5039, 12500⟩
    sWit := ⟨4173, 5000⟩
    tWit := ⟨4173, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨31121, 102400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨31121, 102400⟩, tR := ⟨17809, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨17809, 51200⟩, tR := ⟨8023, 20480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8023, 20480⟩, tR := ⟨11153, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11153, 25600⟩, tR := ⟨49109, 102400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49109, 102400⟩, tR := ⟨26803, 51200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨26803, 51200⟩, tR := ⟨58103, 102400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨11351198139, 549755813888⟩)), .exact) },
      { tL := ⟨58103, 102400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨175, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨175, 256⟩, tR := ⟨373, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨373, 512⟩, tR := ⟨99, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨99, 128⟩, tR := ⟨419, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨419, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨221, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨221, 256⟩, tR := ⟨907, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨907, 1024⟩, tR := ⟨465, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨465, 512⟩, tR := ⟨953, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨953, 1024⟩, tR := ⟨61, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨61, 64⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S08G0 : SupportHGroupSpec :=
  { hLo := ⟨86021, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S08G0B0] }

def supCol3N20To24Strip08 : SupportStripSpec :=
  { rhoLo := ⟨741, 640⟩
    rhoHi := ⟨93, 80⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨473876727, 500000000⟩
    bRhoHiHi := ⟨189550691, 200000000⟩
    bRhoLoHi := ⟨949207767, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S08G0] }

def supCol3N20To24S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40889, 100000⟩
    sWit := ⟨4157, 5000⟩
    tWit := ⟨4157, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨7799, 25600⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨7799, 25600⟩, tR := ⟨4471, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4471, 12800⟩, tR := ⟨2017, 5120⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2017, 5120⟩, tR := ⟨2807, 6400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2807, 6400⟩, tR := ⟨12371, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12371, 25600⟩, tR := ⟨6757, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6757, 12800⟩, tR := ⟨14657, 25600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24018316147, 1099511627776⟩)), .exact) },
      { tL := ⟨14657, 25600⟩, tR := ⟨79, 128⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨13827, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13827, 16384⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨14553, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14553, 16384⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨15279, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15279, 16384⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S09G0 : SupportHGroupSpec :=
  { hLo := ⟨21419, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S09G0B0] }

def supCol3N20To24Strip09 : SupportStripSpec :=
  { rhoLo := ⟨93, 80⟩
    rhoHi := ⟨747, 640⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨189260443, 200000000⟩
    bRhoHiHi := ⟨118287777, 125000000⟩
    bRhoLoHi := ⟨189550691, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S09G0] }

def supCol3N20To24S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨20729, 50000⟩
    sWit := ⟨4141, 5000⟩
    tWit := ⟨4141, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨7799, 25600⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨7799, 25600⟩, tR := ⟨4471, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4471, 12800⟩, tR := ⟨2017, 5120⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2017, 5120⟩, tR := ⟨2807, 6400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2807, 6400⟩, tR := ⟨12371, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12371, 25600⟩, tR := ⟨6757, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6757, 12800⟩, tR := ⟨14657, 25600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨25257306971, 1099511627776⟩)), .exact) },
      { tL := ⟨14657, 25600⟩, tR := ⟨79, 128⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨15273, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15273, 16384⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S10G0 : SupportHGroupSpec :=
  { hLo := ⟨85333, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S10G0B0] }

def supCol3N20To24Strip10 : SupportStripSpec :=
  { rhoLo := ⟨747, 640⟩
    rhoHi := ⟨75, 64⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨236213511, 250000000⟩
    bRhoHiHi := ⟨188970809, 200000000⟩
    bRhoLoHi := ⟨118287777, 125000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S10G0] }

def supCol3N20To24S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨21287, 50000⟩
    sWit := ⟨8219, 10000⟩
    tWit := ⟨8219, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨5483, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5483, 25600⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨7799, 25600⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨7799, 25600⟩, tR := ⟨4471, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4471, 12800⟩, tR := ⟨2017, 5120⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2017, 5120⟩, tR := ⟨2807, 6400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2807, 6400⟩, tR := ⟨12371, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12371, 25600⟩, tR := ⟨6757, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6757, 12800⟩, tR := ⟨14657, 25600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨13914381647, 549755813888⟩)), .exact) },
      { tL := ⟨14657, 25600⟩, tR := ⟨79, 128⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S11G0 : SupportHGroupSpec :=
  { hLo := ⟨5291, 6250⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S11G0B0] }

def supCol3N20To24Strip11 : SupportStripSpec :=
  { rhoLo := ⟨75, 64⟩
    rhoHi := ⟨189, 160⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨470983443, 500000000⟩
    bRhoHiHi := ⟨941966887, 1000000000⟩
    bRhoLoHi := ⟨188970809, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S11G0] }

def supCol3N20To24S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨43661, 100000⟩
    sWit := ⟨8157, 10000⟩
    tWit := ⟨8157, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨61, 200⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨61, 200⟩, tR := ⟨7, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7, 20⟩, tR := ⟨79, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨79, 200⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨53, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨23, 40⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨16209620515, 549755813888⟩)), .exact) },
      { tL := ⟨23, 40⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨5, 8⟩, smooth := some (.line, .upper) },
      { tL := ⟨5, 8⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨14553, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14553, 16384⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨15279, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15279, 16384⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S12G0 : SupportHGroupSpec :=
  { hLo := ⟨83989, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S12G0B0] }

def supCol3N20To24Strip12 : SupportStripSpec :=
  { rhoLo := ⟨189, 160⟩
    rhoHi := ⟨381, 320⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨187818387, 200000000⟩
    bRhoHiHi := ⟨29346623, 31250000⟩
    bRhoLoHi := ⟨941966887, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S12G0] }

def supCol3N20To24S13G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22361, 50000⟩
    sWit := ⟨1619, 2000⟩
    tWit := ⟨1619, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1191, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1191, 51200⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1273, 6400⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2937, 12800⟩, tR := ⟨13, 50⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨61, 200⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨61, 200⟩, tR := ⟨7, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7, 20⟩, tR := ⟨79, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨79, 200⟩, tR := ⟨11, 25⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 25⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨53, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨23, 40⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨4410866849, 137438953472⟩)), .exact) },
      { tL := ⟨23, 40⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨5, 8⟩, smooth := some (.line, .upper) },
      { tL := ⟨5, 8⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N20To24S13G0 : SupportHGroupSpec :=
  { hLo := ⟨83333, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N20To24S13G0B0] }

def supCol3N20To24Strip13 : SupportStripSpec :=
  { rhoLo := ⟨381, 320⟩
    rhoHi := ⟨6, 5⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨936229149, 1000000000⟩
    bRhoHiHi := ⟨18724583, 20000000⟩
    bRhoLoHi := ⟨29346623, 31250000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N20To24S13G0] }

def supCol3N20To24Cover : SupportCoverSpec :=
  { ns := [20, 21, 22, 23, 24]
    rhoStart := ⟨9, 8⟩
    rhoEnd := ⟨6, 5⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N20To24Strip00, supCol3N20To24Strip01, supCol3N20To24Strip02, supCol3N20To24Strip03, supCol3N20To24Strip04, supCol3N20To24Strip05, supCol3N20To24Strip06, supCol3N20To24Strip07, supCol3N20To24Strip08, supCol3N20To24Strip09, supCol3N20To24Strip10, supCol3N20To24Strip11, supCol3N20To24Strip12, supCol3N20To24Strip13] }

end BerryEsseen
