module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N5S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨15827, 50000⟩
    sWit := ⟨9081, 10000⟩
    tWit := ⟨9081, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G0 : SupportHGroupSpec :=
  { hLo := ⟨41653, 50000⟩
    hHi := ⟨91653, 100000⟩
    subcells := [supCol3N5S00G0B0] }

def supCol3N5S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3539, 20000⟩
    sWit := ⟨4587, 5000⟩
    tWit := ⟨4587, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨12962103467, 549755813888⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨3539, 20000⟩
    betaHi := ⟨10617, 40000⟩
    sWit := ⟨9799, 10000⟩
    tWit := ⟨9187, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21600798467, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨10617, 40000⟩
    betaHi := ⟨24773, 80000⟩
    sWit := ⟨1491, 1250⟩
    tWit := ⟨8023, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17120107837, 1099511627776⟩)), .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨24773, 80000⟩
    betaHi := ⟨10617, 32000⟩
    sWit := ⟨3283, 2500⟩
    tWit := ⟨3727, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨10617, 32000⟩
    betaHi := ⟨109709, 320000⟩
    sWit := ⟨13773, 10000⟩
    tWit := ⟨1793, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨109709, 320000⟩
    betaHi := ⟨222957, 640000⟩
    sWit := ⟨1763, 1250⟩
    tWit := ⟨879, 1250⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1B6 : SupportSubcellSpec :=
  { betaLo := ⟨222957, 640000⟩
    betaHi := ⟨3539, 10000⟩
    sWit := ⟨7119, 5000⟩
    tWit := ⟨6973, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨277, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨277, 560⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G1 : SupportHGroupSpec :=
  { hLo := ⟨91653, 100000⟩
    hHi := ⟨374959, 400000⟩
    subcells := [supCol3N5S00G1B0, supCol3N5S00G1B1, supCol3N5S00G1B2, supCol3N5S00G1B3, supCol3N5S00G1B4, supCol3N5S00G1B5, supCol3N5S00G1B6] }

def supCol3N5S00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨34827, 200000⟩
    sWit := ⟨9021, 10000⟩
    tWit := ⟨9021, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨34827, 200000⟩
    betaHi := ⟨104481, 400000⟩
    sWit := ⟨2379, 2500⟩
    tWit := ⟨9107, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21600798467, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨104481, 400000⟩
    betaHi := ⟨243789, 800000⟩
    sWit := ⟨11539, 10000⟩
    tWit := ⟨319, 400⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨243789, 800000⟩
    betaHi := ⟨104481, 320000⟩
    sWit := ⟨12677, 10000⟩
    tWit := ⟨3711, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨104481, 320000⟩
    betaHi := ⟨2124447, 6400000⟩
    sWit := ⟨267, 200⟩
    tWit := ⟨7127, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨2124447, 6400000⟩
    betaHi := ⟨4283721, 12800000⟩
    sWit := ⟨2701, 2000⟩
    tWit := ⟨7059, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B6 : SupportSubcellSpec :=
  { betaLo := ⟨4283721, 12800000⟩
    betaHi := ⟨1079637, 3200000⟩
    sWit := ⟨6783, 5000⟩
    tWit := ⟨703, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B7 : SupportSubcellSpec :=
  { betaLo := ⟨1079637, 3200000⟩
    betaHi := ⟨2194101, 6400000⟩
    sWit := ⟨2719, 2000⟩
    tWit := ⟨1753, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2B8 : SupportSubcellSpec :=
  { betaLo := ⟨2194101, 6400000⟩
    betaHi := ⟨34827, 100000⟩
    sWit := ⟨343, 250⟩
    tWit := ⟨3477, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G2 : SupportHGroupSpec :=
  { hLo := ⟨374959, 400000⟩
    hHi := ⟨151653, 160000⟩
    subcells := [supCol3N5S00G2B0, supCol3N5S00G2B1, supCol3N5S00G2B2, supCol3N5S00G2B3, supCol3N5S00G2B4, supCol3N5S00G2B5, supCol3N5S00G2B6, supCol3N5S00G2B7, supCol3N5S00G2B8] }

def supCol3N5S00G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨15939, 50000⟩
    sWit := ⟨4239, 5000⟩
    tWit := ⟨4239, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G3 : SupportHGroupSpec :=
  { hLo := ⟨151653, 160000⟩
    hHi := ⟨191653, 200000⟩
    subcells := [supCol3N5S00G3B0] }

def supCol3N5S00G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28589, 100000⟩
    sWit := ⟨803, 1000⟩
    tWit := ⟨803, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S00G4 : SupportHGroupSpec :=
  { hLo := ⟨191653, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S00G4B0] }

def supCol3N5Strip00 : SupportStripSpec :=
  { rhoLo := ⟨6, 5⟩
    rhoHi := ⟨3073, 2560⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨93611013, 100000000⟩
    bRhoHiHi := ⟨936110131, 1000000000⟩
    bRhoLoHi := ⟨18724583, 20000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S00G0, supCol3N5S00G1, supCol3N5S00G2, supCol3N5S00G3, supCol3N5S00G4] }

def supCol3N5S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6337, 20000⟩
    sWit := ⟨227, 250⟩
    tWit := ⟨227, 250⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G0 : SupportHGroupSpec :=
  { hLo := ⟨83279, 100000⟩
    hHi := ⟨183279, 200000⟩
    subcells := [supCol3N5S01G0B0] }

def supCol3N5S01G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1417, 8000⟩
    sWit := ⟨2293, 2500⟩
    tWit := ⟨2293, 2500⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨813546533, 34359738368⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨1417, 8000⟩
    betaHi := ⟨4251, 16000⟩
    sWit := ⟨9797, 10000⟩
    tWit := ⟨9187, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21700347509, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨4251, 16000⟩
    betaHi := ⟨9919, 32000⟩
    sWit := ⟨11929, 10000⟩
    tWit := ⟨8021, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨8600265009, 549755813888⟩)), .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨9919, 32000⟩
    betaHi := ⟨4251, 12800⟩
    sWit := ⟨2627, 2000⟩
    tWit := ⟨7451, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨4251, 12800⟩
    betaHi := ⟨43927, 128000⟩
    sWit := ⟨13777, 10000⟩
    tWit := ⟨7169, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨43927, 128000⟩
    betaHi := ⟨1417, 4000⟩
    sWit := ⟨14039, 10000⟩
    tWit := ⟨141, 200⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨277, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨277, 560⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G1 : SupportHGroupSpec :=
  { hLo := ⟨183279, 200000⟩
    hHi := ⟨749837, 800000⟩
    subcells := [supCol3N5S01G1B0, supCol3N5S01G1B1, supCol3N5S01G1B2, supCol3N5S01G1B3, supCol3N5S01G1B4, supCol3N5S01G1B5] }

def supCol3N5S01G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17427, 100000⟩
    sWit := ⟨451, 500⟩
    tWit := ⟨451, 500⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨17427, 100000⟩
    betaHi := ⟨52281, 200000⟩
    sWit := ⟨4757, 5000⟩
    tWit := ⟨4553, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21700347509, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨52281, 200000⟩
    betaHi := ⟨121989, 400000⟩
    sWit := ⟨11539, 10000⟩
    tWit := ⟨3987, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨121989, 400000⟩
    betaHi := ⟨52281, 160000⟩
    sWit := ⟨6339, 5000⟩
    tWit := ⟨371, 500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨52281, 160000⟩
    betaHi := ⟨540237, 1600000⟩
    sWit := ⟨3321, 2500⟩
    tWit := ⟨3573, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨540237, 1600000⟩
    betaHi := ⟨17427, 50000⟩
    sWit := ⟨1353, 1000⟩
    tWit := ⟨703, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G2 : SupportHGroupSpec :=
  { hLo := ⟨749837, 800000⟩
    hHi := ⟨303279, 320000⟩
    subcells := [supCol3N5S01G2B0, supCol3N5S01G2B1, supCol3N5S01G2B2, supCol3N5S01G2B3, supCol3N5S01G2B4, supCol3N5S01G2B5] }

def supCol3N5S01G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31903, 100000⟩
    sWit := ⟨2119, 2500⟩
    tWit := ⟨2119, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G3 : SupportHGroupSpec :=
  { hLo := ⟨303279, 320000⟩
    hHi := ⟨383279, 400000⟩
    subcells := [supCol3N5S01G3B0] }

def supCol3N5S01G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28611, 100000⟩
    sWit := ⟨8027, 10000⟩
    tWit := ⟨8027, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S01G4 : SupportHGroupSpec :=
  { hLo := ⟨383279, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S01G4B0] }

def supCol3N5Strip01 : SupportStripSpec :=
  { rhoLo := ⟨3073, 2560⟩
    rhoHi := ⟨1537, 1280⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨935991131, 1000000000⟩
    bRhoHiHi := ⟨233997783, 250000000⟩
    bRhoLoHi := ⟨936110131, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S01G0, supCol3N5S01G1, supCol3N5S01G2, supCol3N5S01G3, supCol3N5S01G4] }

def supCol3N5S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7929, 25000⟩
    sWit := ⟨4539, 5000⟩
    tWit := ⟨4539, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G0 : SupportHGroupSpec :=
  { hLo := ⟨20813, 25000⟩
    hHi := ⟨45813, 50000⟩
    subcells := [supCol3N5S02G0B0] }

def supCol3N5S02G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35459, 200000⟩
    sWit := ⟨9171, 10000⟩
    tWit := ⟨9171, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨13071500515, 549755813888⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨35459, 200000⟩
    betaHi := ⟨106377, 400000⟩
    sWit := ⟨1959, 2000⟩
    tWit := ⟨4593, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21800125413, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨106377, 400000⟩
    betaHi := ⟨248213, 800000⟩
    sWit := ⟨1193, 1000⟩
    tWit := ⟨8019, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17281140651, 1099511627776⟩)), .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨248213, 800000⟩
    betaHi := ⟨106377, 320000⟩
    sWit := ⟨6569, 5000⟩
    tWit := ⟨7449, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨106377, 320000⟩
    betaHi := ⟨1099229, 3200000⟩
    sWit := ⟨13781, 10000⟩
    tWit := ⟨7167, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨1099229, 3200000⟩
    betaHi := ⟨35459, 100000⟩
    sWit := ⟨3511, 2500⟩
    tWit := ⟨7047, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨277, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨277, 560⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G1 : SupportHGroupSpec :=
  { hLo := ⟨45813, 50000⟩
    hHi := ⟨187439, 200000⟩
    subcells := [supCol3N5S02G1B0, supCol3N5S02G1B1, supCol3N5S02G1B2, supCol3N5S02G1B3, supCol3N5S02G1B4, supCol3N5S02G1B5] }

def supCol3N5S02G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨34881, 200000⟩
    sWit := ⟨8863, 10000⟩
    tWit := ⟨8863, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨29351367009, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨34881, 200000⟩
    betaHi := ⟨104643, 400000⟩
    sWit := ⟨9267, 10000⟩
    tWit := ⟨9, 10⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21800125413, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨104643, 400000⟩
    betaHi := ⟨244167, 800000⟩
    sWit := ⟨11237, 10000⟩
    tWit := ⟨7883, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨244167, 800000⟩
    betaHi := ⟨1011549, 3200000⟩
    sWit := ⟨6237, 5000⟩
    tWit := ⟨1459, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨1011549, 3200000⟩
    betaHi := ⟨4081077, 12800000⟩
    sWit := ⟨6399, 5000⟩
    tWit := ⟨1787, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨4081077, 12800000⟩
    betaHi := ⟨2057979, 6400000⟩
    sWit := ⟨2571, 2000⟩
    tWit := ⟨89, 125⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B6 : SupportSubcellSpec :=
  { betaLo := ⟨2057979, 6400000⟩
    betaHi := ⟨104643, 320000⟩
    sWit := ⟨161, 125⟩
    tWit := ⟨3551, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B7 : SupportSubcellSpec :=
  { betaLo := ⟨104643, 320000⟩
    betaHi := ⟨1081311, 3200000⟩
    sWit := ⟨3233, 2500⟩
    tWit := ⟨1413, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2B8 : SupportSubcellSpec :=
  { betaLo := ⟨1081311, 3200000⟩
    betaHi := ⟨34881, 100000⟩
    sWit := ⟨1317, 1000⟩
    tWit := ⟨139, 200⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G2 : SupportHGroupSpec :=
  { hLo := ⟨187439, 200000⟩
    hHi := ⟨95813, 100000⟩
    subcells := [supCol3N5S02G2B0, supCol3N5S02G2B1, supCol3N5S02G2B2, supCol3N5S02G2B3, supCol3N5S02G2B4, supCol3N5S02G2B5, supCol3N5S02G2B6, supCol3N5S02G2B7, supCol3N5S02G2B8] }

def supCol3N5S02G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14317, 50000⟩
    sWit := ⟨321, 400⟩
    tWit := ⟨321, 400⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S02G3 : SupportHGroupSpec :=
  { hLo := ⟨95813, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S02G3B0] }

def supCol3N5Strip02 : SupportStripSpec :=
  { rhoLo := ⟨1537, 1280⟩
    rhoHi := ⟨615, 512⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨467936077, 500000000⟩
    bRhoHiHi := ⟨187174431, 200000000⟩
    bRhoLoHi := ⟨233997783, 250000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S02G0, supCol3N5S02G1, supCol3N5S02G2, supCol3N5S02G3] }

def supCol3N5S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨15873, 50000⟩
    sWit := ⟨9077, 10000⟩
    tWit := ⟨9077, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G0 : SupportHGroupSpec :=
  { hLo := ⟨10403, 12500⟩
    hHi := ⟨22903, 25000⟩
    subcells := [supCol3N5S03G0B0] }

def supCol3N5S03G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35493, 200000⟩
    sWit := ⟨9169, 10000⟩
    tWit := ⟨9169, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26252742857, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨35493, 200000⟩
    betaHi := ⟨106479, 400000⟩
    sWit := ⟨9793, 10000⟩
    tWit := ⟨4593, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨21900132181, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨106479, 400000⟩
    betaHi := ⟨248451, 800000⟩
    sWit := ⟨11931, 10000⟩
    tWit := ⟨8017, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17361939733, 1099511627776⟩)), .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨248451, 800000⟩
    betaHi := ⟨106479, 320000⟩
    sWit := ⟨13141, 10000⟩
    tWit := ⟨3723, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨106479, 320000⟩
    betaHi := ⟨35493, 100000⟩
    sWit := ⟨6823, 5000⟩
    tWit := ⟨3603, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G1 : SupportHGroupSpec :=
  { hLo := ⟨22903, 25000⟩
    hHi := ⟨93709, 100000⟩
    subcells := [supCol3N5S03G1B0, supCol3N5S03G1B1, supCol3N5S03G1B2, supCol3N5S03G1B3, supCol3N5S03G1B4] }

def supCol3N5S03G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨34909, 100000⟩
    sWit := ⟨2099, 2500⟩
    tWit := ⟨2099, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G2 : SupportHGroupSpec :=
  { hLo := ⟨93709, 100000⟩
    hHi := ⟨47903, 50000⟩
    subcells := [supCol3N5S03G2B0] }

def supCol3N5S03G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28657, 100000⟩
    sWit := ⟨4011, 5000⟩
    tWit := ⟨4011, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S03G3 : SupportHGroupSpec :=
  { hLo := ⟨47903, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S03G3B0] }

def supCol3N5Strip03 : SupportStripSpec :=
  { rhoLo := ⟨615, 512⟩
    rhoHi := ⟨769, 640⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨467876599, 500000000⟩
    bRhoHiHi := ⟨935753199, 1000000000⟩
    bRhoLoHi := ⟨187174431, 200000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S03G0, supCol3N5S03G1, supCol3N5S03G2, supCol3N5S03G3] }

def supCol3N5S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31807, 100000⟩
    sWit := ⟨4537, 5000⟩
    tWit := ⟨4537, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G0 : SupportHGroupSpec :=
  { hLo := ⟨8317, 10000⟩
    hHi := ⟨18317, 20000⟩
    subcells := [supCol3N5S04G0B0] }

def supCol3N5S04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17781, 100000⟩
    sWit := ⟨4583, 5000⟩
    tWit := ⟨4583, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨13236458033, 549755813888⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨17781, 100000⟩
    betaHi := ⟨53343, 200000⟩
    sWit := ⟨9789, 10000⟩
    tWit := ⟨574, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨22100832305, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨53343, 200000⟩
    betaHi := ⟨124467, 400000⟩
    sWit := ⟨11933, 10000⟩
    tWit := ⟨4007, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨124467, 400000⟩
    betaHi := ⟨53343, 160000⟩
    sWit := ⟨13147, 10000⟩
    tWit := ⟨3721, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨53343, 160000⟩
    betaHi := ⟨551211, 1600000⟩
    sWit := ⟨13793, 10000⟩
    tWit := ⟨7159, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨551211, 1600000⟩
    betaHi := ⟨17781, 50000⟩
    sWit := ⟨14057, 10000⟩
    tWit := ⟨7039, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨277, 560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨277, 560⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G1 : SupportHGroupSpec :=
  { hLo := ⟨18317, 20000⟩
    hHi := ⟨74951, 80000⟩
    subcells := [supCol3N5S04G1B0, supCol3N5S04G1B1, supCol3N5S04G1B2, supCol3N5S04G1B3, supCol3N5S04G1B4, supCol3N5S04G1B5] }

def supCol3N5S04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8741, 50000⟩
    sWit := ⟨9013, 10000⟩
    tWit := ⟨9013, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨8741, 50000⟩
    betaHi := ⟨26223, 100000⟩
    sWit := ⟨9503, 10000⟩
    tWit := ⟨569, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨22100832305, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨26223, 100000⟩
    betaHi := ⟨61187, 200000⟩
    sWit := ⟨11537, 10000⟩
    tWit := ⟨498, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨61187, 200000⟩
    betaHi := ⟨26223, 80000⟩
    sWit := ⟨6341, 5000⟩
    tWit := ⟨7413, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨26223, 80000⟩
    betaHi := ⟨533201, 1600000⟩
    sWit := ⟨6679, 5000⟩
    tWit := ⟨7117, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨533201, 1600000⟩
    betaHi := ⟨270971, 800000⟩
    sWit := ⟨13481, 10000⟩
    tWit := ⟨7059, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2B6 : SupportSubcellSpec :=
  { betaLo := ⟨270971, 800000⟩
    betaHi := ⟨8741, 25000⟩
    sWit := ⟨6769, 5000⟩
    tWit := ⟨7021, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G2 : SupportHGroupSpec :=
  { hLo := ⟨74951, 80000⟩
    hHi := ⟨30317, 32000⟩
    subcells := [supCol3N5S04G2B0, supCol3N5S04G2B1, supCol3N5S04G2B2, supCol3N5S04G2B3, supCol3N5S04G2B4, supCol3N5S04G2B5, supCol3N5S04G2B6] }

def supCol3N5S04G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8001, 25000⟩
    sWit := ⟨8467, 10000⟩
    tWit := ⟨8467, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G3 : SupportHGroupSpec :=
  { hLo := ⟨30317, 32000⟩
    hHi := ⟨38317, 40000⟩
    subcells := [supCol3N5S04G3B0] }

def supCol3N5S04G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14351, 50000⟩
    sWit := ⟨501, 625⟩
    tWit := ⟨501, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S04G4 : SupportHGroupSpec :=
  { hLo := ⟨38317, 40000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S04G4B0] }

def supCol3N5Strip04 : SupportStripSpec :=
  { rhoLo := ⟨769, 640⟩
    rhoHi := ⟨1539, 1280⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨233878837, 250000000⟩
    bRhoHiHi := ⟨935515349, 1000000000⟩
    bRhoLoHi := ⟨935753199, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S04G0, supCol3N5S04G1, supCol3N5S04G2, supCol3N5S04G3, supCol3N5S04G4] }

def supCol3N5S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31869, 100000⟩
    sWit := ⟨9071, 10000⟩
    tWit := ⟨9071, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G0 : SupportHGroupSpec :=
  { hLo := ⟨20779, 25000⟩
    hHi := ⟨45779, 50000⟩
    subcells := [supCol3N5S05G0B0] }

def supCol3N5S05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3563, 20000⟩
    sWit := ⟨9163, 10000⟩
    tWit := ⟨9163, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26694008685, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨3563, 20000⟩
    betaHi := ⟨10689, 40000⟩
    sWit := ⟨1957, 2000⟩
    tWit := ⟨9183, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2787805985, 137438953472⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨10689, 40000⟩
    betaHi := ⟨24941, 80000⟩
    sWit := ⟨2387, 2000⟩
    tWit := ⟨801, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨24941, 80000⟩
    betaHi := ⟨10689, 32000⟩
    sWit := ⟨822, 625⟩
    tWit := ⟨7437, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨10689, 32000⟩
    betaHi := ⟨3563, 10000⟩
    sWit := ⟨13661, 10000⟩
    tWit := ⟨1439, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G1 : SupportHGroupSpec :=
  { hLo := ⟨45779, 50000⟩
    hHi := ⟨187337, 200000⟩
    subcells := [supCol3N5S05G1B0, supCol3N5S05G1B1, supCol3N5S05G1B2, supCol3N5S05G1B3, supCol3N5S05G1B4] }

def supCol3N5S05G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17509, 100000⟩
    sWit := ⟨8853, 10000⟩
    tWit := ⟨8853, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨29920251871, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨17509, 100000⟩
    betaHi := ⟨52527, 200000⟩
    sWit := ⟨9251, 10000⟩
    tWit := ⟨8997, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨52527, 200000⟩
    betaHi := ⟨122563, 400000⟩
    sWit := ⟨702, 625⟩
    tWit := ⟨63, 80⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨122563, 400000⟩
    betaHi := ⟨52527, 160000⟩
    sWit := ⟨2469, 2000⟩
    tWit := ⟨3663, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨52527, 160000⟩
    betaHi := ⟨17509, 50000⟩
    sWit := ⟨1601, 1250⟩
    tWit := ⟨3547, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G2 : SupportHGroupSpec :=
  { hLo := ⟨187337, 200000⟩
    hHi := ⟨95779, 100000⟩
    subcells := [supCol3N5S05G2B0, supCol3N5S05G2B1, supCol3N5S05G2B2, supCol3N5S05G2B3, supCol3N5S05G2B4] }

def supCol3N5S05G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28747, 100000⟩
    sWit := ⟨8011, 10000⟩
    tWit := ⟨8011, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S05G3 : SupportHGroupSpec :=
  { hLo := ⟨95779, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S05G3B0] }

def supCol3N5Strip05 : SupportStripSpec :=
  { rhoLo := ⟨1539, 1280⟩
    rhoHi := ⟨77, 64⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨935277583, 1000000000⟩
    bRhoHiHi := ⟨58454849, 62500000⟩
    bRhoLoHi := ⟨935515349, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S05G0, supCol3N5S05G1, supCol3N5S05G2, supCol3N5S05G3] }

def supCol3N5S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3193, 10000⟩
    sWit := ⟨9069, 10000⟩
    tWit := ⟨9069, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G0 : SupportHGroupSpec :=
  { hLo := ⟨41531, 50000⟩
    hHi := ⟨91531, 100000⟩
    subcells := [supCol3N5S06G0B0] }

def supCol3N5S06G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35699, 200000⟩
    sWit := ⟨229, 250⟩
    tWit := ⟨229, 250⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26916020713, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨35699, 200000⟩
    betaHi := ⟨107097, 400000⟩
    sWit := ⟨9781, 10000⟩
    tWit := ⟨4591, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨22504978907, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨107097, 400000⟩
    betaHi := ⟨249893, 800000⟩
    sWit := ⟨11937, 10000⟩
    tWit := ⟨8007, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨249893, 800000⟩
    betaHi := ⟨107097, 320000⟩
    sWit := ⟨6579, 5000⟩
    tWit := ⟨929, 1250⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨107097, 320000⟩
    betaHi := ⟨35699, 100000⟩
    sWit := ⟨13669, 10000⟩
    tWit := ⟨719, 1000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G1 : SupportHGroupSpec :=
  { hLo := ⟨91531, 100000⟩
    hHi := ⟨374593, 400000⟩
    subcells := [supCol3N5S06G1B0, supCol3N5S06G1B1, supCol3N5S06G1B2, supCol3N5S06G1B3, supCol3N5S06G1B4] }

def supCol3N5S06G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1096, 3125⟩
    sWit := ⟨524, 625⟩
    tWit := ⟨524, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16111, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16111, 25600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨1355, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 2048⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨1433, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1433, 2048⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G2 : SupportHGroupSpec :=
  { hLo := ⟨374593, 400000⟩
    hHi := ⟨191531, 200000⟩
    subcells := [supCol3N5S06G2B0] }

def supCol3N5S06G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3599, 12500⟩
    sWit := ⟨1601, 2000⟩
    tWit := ⟨1601, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S06G3 : SupportHGroupSpec :=
  { hLo := ⟨191531, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S06G3B0] }

def supCol3N5Strip06 : SupportStripSpec :=
  { rhoLo := ⟨77, 64⟩
    rhoHi := ⟨1541, 1280⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨935039901, 1000000000⟩
    bRhoHiHi := ⟨467519951, 500000000⟩
    bRhoLoHi := ⟨58454849, 62500000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S06G0, supCol3N5S06G1, supCol3N5S06G2, supCol3N5S06G3] }

def supCol3N5S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3999, 12500⟩
    sWit := ⟨4533, 5000⟩
    tWit := ⟨4533, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S07G0 : SupportHGroupSpec :=
  { hLo := ⟨83009, 100000⟩
    hHi := ⟨183009, 200000⟩
    subcells := [supCol3N5S07G0B0] }

def supCol3N5S07G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨19591, 100000⟩
    sWit := ⟨8789, 10000⟩
    tWit := ⟨8789, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨22708425385, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S07G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨19591, 100000⟩
    betaHi := ⟨58773, 200000⟩
    sWit := ⟨2359, 2500⟩
    tWit := ⟨8803, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S07G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨58773, 200000⟩
    betaHi := ⟨19591, 50000⟩
    sWit := ⟨2243, 2000⟩
    tWit := ⟨1541, 2000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨751, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨751, 1400⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S07G1 : SupportHGroupSpec :=
  { hLo := ⟨183009, 200000⟩
    hHi := ⟨383009, 400000⟩
    subcells := [supCol3N5S07G1B0, supCol3N5S07G1B1, supCol3N5S07G1B2] }

def supCol3N5S07G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7209, 25000⟩
    sWit := ⟨4, 5⟩
    tWit := ⟨4, 5⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S07G2 : SupportHGroupSpec :=
  { hLo := ⟨383009, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S07G2B0] }

def supCol3N5Strip07 : SupportStripSpec :=
  { rhoLo := ⟨1541, 1280⟩
    rhoHi := ⟨771, 640⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨7303143, 7812500⟩
    bRhoHiHi := ⟨186960461, 200000000⟩
    bRhoLoHi := ⟨467519951, 500000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S07G0, supCol3N5S07G1, supCol3N5S07G2] }

def supCol3N5S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨32113, 100000⟩
    sWit := ⟨453, 500⟩
    tWit := ⟨453, 500⟩
    c := ⟨59, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24244926105, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G0 : SupportHGroupSpec :=
  { hLo := ⟨82901, 100000⟩
    hHi := ⟨182901, 200000⟩
    subcells := [supCol3N5S08G0B0] }

def supCol3N5S08G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨561, 3125⟩
    sWit := ⟨9151, 10000⟩
    tWit := ⟨9151, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6896893313, 274877906944⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨693, 1024⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨5427, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5427, 7168⟩, tR := ⟨1429, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1429, 1792⟩, tR := ⟨6005, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6005, 7168⟩, tR := ⟨3147, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3147, 3584⟩, tR := ⟨6583, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6583, 7168⟩, tR := ⟨859, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨859, 896⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨561, 3125⟩
    betaHi := ⟨1683, 6250⟩
    sWit := ⟨9769, 10000⟩
    tWit := ⟨9179, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨1683, 6250⟩
    betaHi := ⟨3927, 12500⟩
    sWit := ⟨1493, 1250⟩
    tWit := ⟨1999, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨3927, 12500⟩
    betaHi := ⟨1683, 5000⟩
    sWit := ⟨1647, 1250⟩
    tWit := ⟨3709, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨1683, 5000⟩
    betaHi := ⟨17391, 50000⟩
    sWit := ⟨6917, 5000⟩
    tWit := ⟨1783, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨17391, 50000⟩
    betaHi := ⟨1122, 3125⟩
    sWit := ⟨14103, 10000⟩
    tWit := ⟨1753, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨481, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨481, 10240⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨139, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 2048⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨909, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨909, 10240⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨1123, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1123, 10240⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨1337, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1337, 10240⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨1551, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1551, 10240⟩, tR := ⟨829, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨829, 5120⟩, tR := ⟨353, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 2048⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨337, 1024⟩, tR := ⟨3477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3477, 10240⟩, tR := ⟨7, 20⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1007, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1007, 2800⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨1061, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1061, 2800⟩, tR := ⟨68, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨68, 175⟩, tR := ⟨571, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨571, 1400⟩, tR := ⟨299, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨299, 700⟩, tR := ⟨25, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 56⟩, tR := ⟨163, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 350⟩, tR := ⟨97, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨97, 200⟩, tR := ⟨353, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨353, 700⟩, tR := ⟨1439, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1439, 2800⟩, tR := ⟨733, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨733, 1400⟩, tR := ⟨1493, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2800⟩, tR := ⟨19, 35⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 35⟩, tR := ⟨221, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 400⟩, tR := ⟨787, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1400⟩, tR := ⟨1601, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1601, 2800⟩, tR := ⟨407, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨407, 700⟩, tR := ⟨331, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨331, 560⟩, tR := ⟨841, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 1400⟩, tR := ⟨1709, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1709, 2800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G1 : SupportHGroupSpec :=
  { hLo := ⟨182901, 200000⟩
    hHi := ⟨748703, 800000⟩
    subcells := [supCol3N5S08G1B0, supCol3N5S08G1B1, supCol3N5S08G1B2, supCol3N5S08G1B3, supCol3N5S08G1B4, supCol3N5S08G1B5] }

def supCol3N5S08G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35233, 200000⟩
    sWit := ⟨4419, 5000⟩
    tWit := ⟨4419, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨30841824957, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨697, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨697, 1024⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨35233, 200000⟩
    betaHi := ⟨105699, 400000⟩
    sWit := ⟨4613, 5000⟩
    tWit := ⟨562, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨191, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨105699, 400000⟩
    betaHi := ⟨246631, 800000⟩
    sWit := ⟨11223, 10000⟩
    tWit := ⟨7863, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨246631, 800000⟩
    betaHi := ⟨1021757, 3200000⟩
    sWit := ⟨6239, 5000⟩
    tWit := ⟨7269, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨1021757, 3200000⟩
    betaHi := ⟨2078747, 6400000⟩
    sWit := ⟨12773, 10000⟩
    tWit := ⟨1783, 2500⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨11775, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11775, 14336⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B5 : SupportSubcellSpec :=
  { betaLo := ⟨2078747, 6400000⟩
    betaHi := ⟨105699, 320000⟩
    sWit := ⟨1289, 1000⟩
    tWit := ⟨283, 400⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B6 : SupportSubcellSpec :=
  { betaLo := ⟨105699, 320000⟩
    betaHi := ⟨1092223, 3200000⟩
    sWit := ⟨12943, 10000⟩
    tWit := ⟨7037, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2B7 : SupportSubcellSpec :=
  { betaLo := ⟨1092223, 3200000⟩
    betaHi := ⟨35233, 100000⟩
    sWit := ⟨6593, 5000⟩
    tWit := ⟨6921, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨2453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2453, 51200⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨711, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨711, 10240⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨4657, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4657, 51200⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨5759, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5759, 51200⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨6861, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6861, 51200⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨7963, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7963, 51200⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨1813, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 10240⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨10167, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10167, 51200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨11269, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11269, 51200⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨12371, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12371, 51200⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨36313, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨36313, 102400⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨111, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 200⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨10643, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10643, 14336⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨11209, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11209, 14336⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨1763, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1763, 2048⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨13473, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13473, 14336⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G2 : SupportHGroupSpec :=
  { hLo := ⟨748703, 800000⟩
    hHi := ⟨382901, 400000⟩
    subcells := [supCol3N5S08G2B0, supCol3N5S08G2B1, supCol3N5S08G2B2, supCol3N5S08G2B3, supCol3N5S08G2B4, supCol3N5S08G2B5, supCol3N5S08G2B6, supCol3N5S08G2B7] }

def supCol3N5S08G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14463, 50000⟩
    sWit := ⟨7989, 10000⟩
    tWit := ⟨7989, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1351, 51200⟩, tR := ⟨951, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨951, 25600⟩, tR := ⟨751, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨751, 12800⟩, tR := ⟨2053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2053, 25600⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨631, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S08G3 : SupportHGroupSpec :=
  { hLo := ⟨382901, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S08G3B0] }

def supCol3N5Strip08 : SupportStripSpec :=
  { rhoLo := ⟨771, 640⟩
    rhoHi := ⟨193, 160⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨467163681, 500000000⟩
    bRhoHiHi := ⟨934327363, 1000000000⟩
    bRhoLoHi := ⟨186960461, 200000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S08G0, supCol3N5S08G1, supCol3N5S08G2, supCol3N5S08G3] }


end BerryEsseen
