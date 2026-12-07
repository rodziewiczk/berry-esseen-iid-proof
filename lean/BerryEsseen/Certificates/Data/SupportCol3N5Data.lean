module

public import BerryEsseen.Certificates.Data.SupportCol3N5DataSubtrees

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N5S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6447, 20000⟩
    sWit := ⟨1811, 2000⟩
    tWit := ⟨1811, 2000⟩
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

def supCol3N5S09G0 : SupportHGroupSpec :=
  { hLo := ⟨41397, 50000⟩
    hHi := ⟨91397, 100000⟩
    subcells := [supCol3N5S09G0B0] }

def supCol3N5S09G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨39479, 200000⟩
    sWit := ⟨8773, 10000⟩
    tWit := ⟨8773, 10000⟩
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
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨39479, 200000⟩
    betaHi := ⟨118437, 400000⟩
    sWit := ⟨1177, 1250⟩
    tWit := ⟨4397, 5000⟩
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
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨118437, 400000⟩
    betaHi := ⟨513227, 1600000⟩
    sWit := ⟨12049, 10000⟩
    tWit := ⟨1863, 2500⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨23, 32⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨369, 512⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 256⟩, tR := ⟨5463, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5463, 7168⟩, tR := ⟨2873, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2873, 3584⟩, tR := ⟨6029, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6029, 7168⟩, tR := ⟨789, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 896⟩, tR := ⟨12907, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12907, 14336⟩, tR := ⟨6595, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6595, 7168⟩, tR := ⟨3439, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3439, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S09G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨513227, 1600000⟩
    betaHi := ⟨829059, 2560000⟩
    sWit := ⟨801, 625⟩
    tWit := ⟨711, 1000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨829059, 2560000⟩
    betaHi := ⟨2092387, 6400000⟩
    sWit := ⟨12881, 10000⟩
    tWit := ⟨7077, 10000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨2092387, 6400000⟩
    betaHi := ⟨1065933, 3200000⟩
    sWit := ⟨1291, 1000⟩
    tWit := ⟨7057, 10000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B6 : SupportSubcellSpec :=
  { betaLo := ⟨1065933, 3200000⟩
    betaHi := ⟨276353, 800000⟩
    sWit := ⟨1297, 1000⟩
    tWit := ⟨1403, 2000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B7 : SupportSubcellSpec :=
  { betaLo := ⟨276353, 800000⟩
    betaHi := ⟨118437, 320000⟩
    sWit := ⟨13101, 10000⟩
    tWit := ⟨6927, 10000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1B8 : SupportSubcellSpec :=
  { betaLo := ⟨118437, 320000⟩
    betaHi := ⟨39479, 100000⟩
    sWit := ⟨13679, 10000⟩
    tWit := ⟨1333, 2000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G1 : SupportHGroupSpec :=
  { hLo := ⟨91397, 100000⟩
    hHi := ⟨191397, 200000⟩
    subcells := [supCol3N5S09G1B0, supCol3N5S09G1B1, supCol3N5S09G1B2, supCol3N5S09G1B3, supCol3N5S09G1B4, supCol3N5S09G1B5, supCol3N5S09G1B6, supCol3N5S09G1B7, supCol3N5S09G1B8] }

def supCol3N5S09G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14507, 50000⟩
    sWit := ⟨3989, 5000⟩
    tWit := ⟨3989, 5000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S09G2 : SupportHGroupSpec :=
  { hLo := ⟨191397, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S09G2B0] }

def supCol3N5Strip09 : SupportStripSpec :=
  { rhoLo := ⟨193, 160⟩
    rhoHi := ⟨773, 640⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨186770551, 200000000⟩
    bRhoHiHi := ⟨233463189, 250000000⟩
    bRhoLoHi := ⟨934327363, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S09G0, supCol3N5S09G1, supCol3N5S09G2] }

def supCol3N5S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨45673, 100000⟩
    sWit := ⟨761, 1000⟩
    tWit := ⟨761, 1000⟩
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
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S10G0 : SupportHGroupSpec :=
  { hLo := ⟨4137, 5000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S10G0B0] }

def supCol3N5Strip10 : SupportStripSpec :=
  { rhoLo := ⟨773, 640⟩
    rhoHi := ⟨1547, 1280⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨466807789, 500000000⟩
    bRhoHiHi := ⟨933615579, 1000000000⟩
    bRhoLoHi := ⟨233463189, 250000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S10G0] }

def supCol3N5S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8089, 25000⟩
    sWit := ⟨9049, 10000⟩
    tWit := ⟨9049, 10000⟩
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
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N5S11G0 : SupportHGroupSpec :=
  { hLo := ⟨82687, 100000⟩
    hHi := ⟨182687, 200000⟩
    subcells := [supCol3N5S11G0B0] }

def supCol3N5S11G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1447, 8000⟩
    sWit := ⟨9139, 10000⟩
    tWit := ⟨9139, 10000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨38981771109, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨49007637439, 1099511627776⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some ((.coord .cos .cosAdd .left), .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨1447, 8000⟩
    betaHi := ⟨4341, 16000⟩
    sWit := ⟨1219, 1250⟩
    tWit := ⟨4587, 5000⟩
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

def supCol3N5S11G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨4341, 16000⟩
    betaHi := ⟨10129, 32000⟩
    sWit := ⟨11951, 10000⟩
    tWit := ⟨3991, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨10129, 32000⟩
    betaHi := ⟨4341, 12800⟩
    sWit := ⟨13199, 10000⟩
    tWit := ⟨7399, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨4341, 12800⟩
    betaHi := ⟨1447, 4000⟩
    sWit := ⟨13723, 10000⟩
    tWit := ⟨3577, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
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
      { tL := ⟨31, 50⟩, tR := ⟨32183, 51200⟩, smooth := some (.line, .upper) },
      { tL := ⟨32183, 51200⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨33061, 51200⟩, smooth := some (.line, .upper) },
      { tL := ⟨33061, 51200⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G1 : SupportHGroupSpec :=
  { hLo := ⟨182687, 200000⟩
    hHi := ⟨748061, 800000⟩
    subcells := [supCol3N5S11G1B0, supCol3N5S11G1B1, supCol3N5S11G1B2, supCol3N5S11G1B3, supCol3N5S11G1B4] }

def supCol3N5S11G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7089, 20000⟩
    sWit := ⟨4177, 5000⟩
    tWit := ⟨4177, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨7037, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7037, 51200⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨8171, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8171, 51200⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨1861, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 10240⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨10439, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10439, 51200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨11573, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11573, 51200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨1213, 2400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1213, 2400⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨32183, 51200⟩, smooth := some (.line, .upper) },
      { tL := ⟨32183, 51200⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨33061, 51200⟩, smooth := some (.line, .upper) },
      { tL := ⟨33061, 51200⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨10877, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10877, 14336⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨12997, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12997, 14336⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨13527, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13527, 14336⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G2 : SupportHGroupSpec :=
  { hLo := ⟨748061, 800000⟩
    hHi := ⟨382687, 400000⟩
    subcells := [supCol3N5S11G2B0] }

def supCol3N5S11G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14551, 50000⟩
    sWit := ⟨7967, 10000⟩
    tWit := ⟨7967, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S11G3 : SupportHGroupSpec :=
  { hLo := ⟨382687, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S11G3B0] }

def supCol3N5Strip11 : SupportStripSpec :=
  { rhoLo := ⟨1547, 1280⟩
    rhoHi := ⟨387, 320⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨233344621, 250000000⟩
    bRhoHiHi := ⟨186675697, 200000000⟩
    bRhoLoHi := ⟨933615579, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S11G0, supCol3N5S11G1, supCol3N5S11G2, supCol3N5S11G3] }

def supCol3N5S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8119, 25000⟩
    sWit := ⟨2261, 2500⟩
    tWit := ⟨2261, 2500⟩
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

def supCol3N5S12G0 : SupportHGroupSpec :=
  { hLo := ⟨4129, 5000⟩
    hHi := ⟨9129, 10000⟩
    subcells := [supCol3N5S12G0B0] }

def supCol3N5S12G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨17223, 50000⟩
    sWit := ⟨353, 400⟩
    tWit := ⟨353, 400⟩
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
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24368953465, 1099511627776⟩)), .exact) },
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

def supCol3N5S12G1 : SupportHGroupSpec :=
  { hLo := ⟨9129, 10000⟩
    hHi := ⟨73903, 80000⟩
    subcells := [supCol3N5S12G1B0] }

def supCol3N5S12G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3539, 10000⟩
    sWit := ⟨109, 125⟩
    tWit := ⟨109, 125⟩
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

def supCol3N5S12G2 : SupportHGroupSpec :=
  { hLo := ⟨73903, 80000⟩
    hHi := ⟨148677, 160000⟩
    subcells := [supCol3N5S12G2B0] }

def supCol3N5S12G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35853, 100000⟩
    sWit := ⟨8669, 10000⟩
    tWit := ⟨8669, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨7037, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7037, 51200⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨8171, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8171, 51200⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨1861, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 10240⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨10439, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10439, 51200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨11573, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11573, 51200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨1213, 2400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1213, 2400⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨33061, 51200⟩, smooth := some (.line, .upper) },
      { tL := ⟨33061, 51200⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨12997, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12997, 14336⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G3 : SupportHGroupSpec :=
  { hLo := ⟨148677, 160000⟩
    hHi := ⟨11929, 12800⟩
    subcells := [supCol3N5S12G3B0] }

def supCol3N5S12G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18041, 100000⟩
    sWit := ⟨4579, 5000⟩
    tWit := ⟨4579, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨751, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨99203895, 274877906944⟩)) },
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
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨29210814485, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨5391, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5391, 7168⟩, tR := ⟨2843, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3584⟩, tR := ⟨5981, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5981, 7168⟩, tR := ⟨1569, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1569, 1792⟩, tR := ⟨6571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6571, 7168⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G4B1 : SupportSubcellSpec :=
  { betaLo := ⟨18041, 100000⟩
    betaHi := ⟨54123, 200000⟩
    sWit := ⟨9767, 10000⟩
    tWit := ⟨9197, 10000⟩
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
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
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

def supCol3N5S12G4B2 : SupportSubcellSpec :=
  { betaLo := ⟨54123, 200000⟩
    betaHi := ⟨126287, 400000⟩
    sWit := ⟨11967, 10000⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24368953465, 1099511627776⟩)), .exact) },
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

def supCol3N5S12G4B3 : SupportSubcellSpec :=
  { betaLo := ⟨126287, 400000⟩
    betaHi := ⟨54123, 160000⟩
    sWit := ⟨826, 625⟩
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

def supCol3N5S12G4B4 : SupportSubcellSpec :=
  { betaLo := ⟨54123, 160000⟩
    betaHi := ⟨559271, 1600000⟩
    sWit := ⟨13883, 10000⟩
    tWit := ⟨3567, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16311, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16311, 25600⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨357, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨357, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G4B5 : SupportSubcellSpec :=
  { betaLo := ⟨559271, 1600000⟩
    betaHi := ⟨1136583, 3200000⟩
    sWit := ⟨3557, 2500⟩
    tWit := ⟨6991, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G4B6 : SupportSubcellSpec :=
  { betaLo := ⟨1136583, 3200000⟩
    betaHi := ⟨2291207, 6400000⟩
    sWit := ⟨14403, 10000⟩
    tWit := ⟨173, 250⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G4B7 : SupportSubcellSpec :=
  { betaLo := ⟨2291207, 6400000⟩
    betaHi := ⟨18041, 50000⟩
    sWit := ⟨7237, 5000⟩
    tWit := ⟨689, 1000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨569, 1400⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨569, 1400⟩, tR := ⟨1151, 2800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1151, 2800⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G4 : SupportHGroupSpec :=
  { hLo := ⟨11929, 12800⟩
    hHi := ⟨597321, 640000⟩
    subcells := [supCol3N5S12G4B0, supCol3N5S12G4B1, supCol3N5S12G4B2, supCol3N5S12G4B3, supCol3N5S12G4B4, supCol3N5S12G4B5, supCol3N5S12G4B6, supCol3N5S12G4B7] }

def supCol3N5S12G5B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35907, 200000⟩
    sWit := ⟨9139, 10000⟩
    tWit := ⟨9139, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨751, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨99203895, 274877906944⟩)) },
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
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨29210814485, 1099511627776⟩)), .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨181, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨181, 256⟩, tR := ⟨363, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨363, 512⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨91, 128⟩, tR := ⟨385, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨385, 512⟩, tR := ⟨203, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨203, 256⟩, tR := ⟨427, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨427, 512⟩, tR := ⟨7, 8⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7, 8⟩, tR := ⟨469, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨469, 512⟩, tR := ⟨245, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨245, 256⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G5B1 : SupportSubcellSpec :=
  { betaLo := ⟨35907, 200000⟩
    betaHi := ⟨107721, 400000⟩
    sWit := ⟨2431, 2500⟩
    tWit := ⟨9191, 10000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨39478999607, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨49007637439, 1099511627776⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G5B2 : SupportSubcellSpec :=
  { betaLo := ⟨107721, 400000⟩
    betaHi := ⟨251349, 800000⟩
    sWit := ⟨11901, 10000⟩
    tWit := ⟨4003, 5000⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24368953465, 1099511627776⟩)), .exact) },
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

def supCol3N5S12G5B3 : SupportSubcellSpec :=
  { betaLo := ⟨251349, 800000⟩
    betaHi := ⟨107721, 320000⟩
    sWit := ⟨2627, 2000⟩
    tWit := ⟨1857, 2500⟩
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

def supCol3N5S12G5B4 : SupportSubcellSpec :=
  { betaLo := ⟨107721, 320000⟩
    betaHi := ⟨1113117, 3200000⟩
    sWit := ⟨6897, 5000⟩
    tWit := ⟨7141, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨13473, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13473, 51200⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨583, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 2048⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨15677, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G5B5 : SupportSubcellSpec :=
  { betaLo := ⟨1113117, 3200000⟩
    betaHi := ⟨2262141, 6400000⟩
    sWit := ⟨7067, 5000⟩
    tWit := ⟨6999, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G5B6 : SupportSubcellSpec :=
  { betaLo := ⟨2262141, 6400000⟩
    betaHi := ⟨35907, 100000⟩
    sWit := ⟨892, 625⟩
    tWit := ⟨6939, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2151, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2151, 102400⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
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
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G5 : SupportHGroupSpec :=
  { hLo := ⟨597321, 640000⟩
    hHi := ⟨37387, 40000⟩
    subcells := [supCol3N5S12G5B0, supCol3N5S12G5B1, supCol3N5S12G5B2, supCol3N5S12G5B3, supCol3N5S12G5B4, supCol3N5S12G5B5, supCol3N5S12G5B6] }

def supCol3N5S12G6B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35551, 200000⟩
    sWit := ⟨8977, 10000⟩
    tWit := ⟨8977, 10000⟩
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

def supCol3N5S12G6B1 : SupportSubcellSpec :=
  { betaLo := ⟨35551, 200000⟩
    betaHi := ⟨106653, 400000⟩
    sWit := ⟨9441, 10000⟩
    tWit := ⟨1819, 2000⟩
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
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨24368953465, 1099511627776⟩)), .exact) },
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

def supCol3N5S12G6B2 : SupportSubcellSpec :=
  { betaLo := ⟨106653, 400000⟩
    betaHi := ⟨248857, 800000⟩
    sWit := ⟨11523, 10000⟩
    tWit := ⟨7939, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G6B3 : SupportSubcellSpec :=
  { betaLo := ⟨248857, 800000⟩
    betaHi := ⟨106653, 320000⟩
    sWit := ⟨6349, 5000⟩
    tWit := ⟨7373, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G6B4 : SupportSubcellSpec :=
  { betaLo := ⟨106653, 320000⟩
    betaHi := ⟨2168611, 6400000⟩
    sWit := ⟨13393, 10000⟩
    tWit := ⟨7073, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G6B5 : SupportSubcellSpec :=
  { betaLo := ⟨2168611, 6400000⟩
    betaHi := ⟨1102081, 3200000⟩
    sWit := ⟨169, 125⟩
    tWit := ⟨3507, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2151, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2151, 102400⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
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
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G6B6 : SupportSubcellSpec :=
  { betaLo := ⟨1102081, 3200000⟩
    betaHi := ⟨35551, 100000⟩
    sWit := ⟨679, 500⟩
    tWit := ⟨279, 400⟩
    c := ⟨57, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2151, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2151, 102400⟩, tR := ⟨1351, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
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
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨16493, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16493, 25600⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G6 : SupportHGroupSpec :=
  { hLo := ⟨37387, 40000⟩
    hHi := ⟨15129, 16000⟩
    subcells := [supCol3N5S12G6B0, supCol3N5S12G6B1, supCol3N5S12G6B2, supCol3N5S12G6B3, supCol3N5S12G6B4, supCol3N5S12G6B5, supCol3N5S12G6B6] }

def supCol3N5S12G7B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6509, 20000⟩
    sWit := ⟨8421, 10000⟩
    tWit := ⟨8421, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G7 : SupportHGroupSpec :=
  { hLo := ⟨15129, 16000⟩
    hHi := ⟨19129, 20000⟩
    subcells := [supCol3N5S12G7B0] }

def supCol3N5S12G8B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2919, 10000⟩
    sWit := ⟨1989, 2500⟩
    tWit := ⟨1989, 2500⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S12G8 : SupportHGroupSpec :=
  { hLo := ⟨19129, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S12G8B0] }

def supCol3N5Strip12 : SupportStripSpec :=
  { rhoLo := ⟨387, 320⟩
    rhoHi := ⟨155, 128⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨932904549, 1000000000⟩
    bRhoHiHi := ⟨18658091, 20000000⟩
    bRhoLoHi := ⟨186675697, 200000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S12G0, supCol3N5S12G1, supCol3N5S12G2, supCol3N5S12G3, supCol3N5S12G4, supCol3N5S12G5, supCol3N5S12G6, supCol3N5S12G7, supCol3N5S12G8] }

def supCol3N5S13G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8149, 25000⟩
    sWit := ⟨4519, 5000⟩
    tWit := ⟨4519, 5000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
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
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨39979379217, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G0 : SupportHGroupSpec :=
  { hLo := ⟨41237, 50000⟩
    hHi := ⟨91237, 100000⟩
    subcells := [supCol3N5S13G0B0] }

def supCol3N5S13G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9111, 50000⟩
    sWit := ⟨9127, 10000⟩
    tWit := ⟨9127, 10000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨39979379217, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨49007637439, 1099511627776⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some ((.coord .cos .cosAdd .left), .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨9111, 50000⟩
    betaHi := ⟨27333, 100000⟩
    sWit := ⟨1217, 1250⟩
    tWit := ⟨9169, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨10982775217, 274877906944⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨10261777675, 549755813888⟩)), .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨27333, 100000⟩
    betaHi := ⟨63777, 200000⟩
    sWit := ⟨11959, 10000⟩
    tWit := ⟨498, 625⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨63777, 200000⟩
    betaHi := ⟨27333, 80000⟩
    sWit := ⟨6611, 5000⟩
    tWit := ⟨7381, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨27333, 80000⟩
    betaHi := ⟨282441, 800000⟩
    sWit := ⟨6949, 5000⟩
    tWit := ⟨7091, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨282441, 800000⟩
    betaHi := ⟨9111, 25000⟩
    sWit := ⟨567, 400⟩
    tWit := ⟨871, 1250⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G1 : SupportHGroupSpec :=
  { hLo := ⟨91237, 100000⟩
    hHi := ⟨373711, 400000⟩
    subcells := [supCol3N5S13G1B0, supCol3N5S13G1B1, supCol3N5S13G1B2, supCol3N5S13G1B3, supCol3N5S13G1B4, supCol3N5S13G1B5] }

def supCol3N5S13G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7131, 20000⟩
    sWit := ⟨8337, 10000⟩
    tWit := ⟨8337, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2167, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2167, 102400⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨7037, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7037, 51200⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨8171, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8171, 51200⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨1861, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 10240⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨10439, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10439, 51200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨11573, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11573, 51200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨1213, 2400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1213, 2400⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨10877, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10877, 14336⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨12997, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12997, 14336⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨13527, 14336⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13527, 14336⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G2 : SupportHGroupSpec :=
  { hLo := ⟨373711, 400000⟩
    hHi := ⟨191237, 200000⟩
    subcells := [supCol3N5S13G2B0] }

def supCol3N5S13G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨29277, 100000⟩
    sWit := ⟨1589, 2000⟩
    tWit := ⟨1589, 2000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S13G3 : SupportHGroupSpec :=
  { hLo := ⟨191237, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S13G3B0] }

def supCol3N5Strip13 : SupportStripSpec :=
  { rhoLo := ⟨155, 128⟩
    rhoHi := ⟨97, 80⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨233107737, 250000000⟩
    bRhoHiHi := ⟨932430949, 1000000000⟩
    bRhoLoHi := ⟨18658091, 20000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S13G0, supCol3N5S13G1, supCol3N5S13G2, supCol3N5S13G3] }

def supCol3N5S14G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8179, 25000⟩
    sWit := ⟨9033, 10000⟩
    tWit := ⟨9033, 10000⟩
    c := ⟨23, 8⟩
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
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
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
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨20241454969, 549755813888⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨187, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨187, 256⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨47, 64⟩, tR := ⟨5535, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5535, 7168⟩, tR := ⟨2903, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2903, 3584⟩, tR := ⟨6077, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6077, 7168⟩, tR := ⟨1587, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1587, 1792⟩, tR := ⟨6619, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6619, 7168⟩, tR := ⟨3445, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G0 : SupportHGroupSpec :=
  { hLo := ⟨2574, 3125⟩
    hHi := ⟨5699, 6250⟩
    subcells := [supCol3N5S14G0B0] }

def supCol3N5S14G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40069, 200000⟩
    sWit := ⟨8741, 10000⟩
    tWit := ⟨8741, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨2777822933, 68719476736⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1316963437, 34359738368⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨40069, 200000⟩
    betaHi := ⟨120207, 400000⟩
    sWit := ⟨4687, 5000⟩
    tWit := ⟨1097, 1250⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨120207, 400000⟩
    betaHi := ⟨520897, 1600000⟩
    sWit := ⟨12061, 10000⟩
    tWit := ⟨1483, 2000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨7037, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7037, 51200⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨11573, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11573, 51200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨520897, 1600000⟩
    betaHi := ⟨1081863, 3200000⟩
    sWit := ⟨3183, 2500⟩
    tWit := ⟨7103, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨1081863, 3200000⟩
    betaHi := ⟨280483, 800000⟩
    sWit := ⟨2601, 2000⟩
    tWit := ⟨6971, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨280483, 800000⟩
    betaHi := ⟨120207, 320000⟩
    sWit := ⟨13141, 10000⟩
    tWit := ⟨6881, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨12011, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12011, 12288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1B6 : SupportSubcellSpec :=
  { betaLo := ⟨120207, 320000⟩
    betaHi := ⟨40069, 100000⟩
    sWit := ⟨1717, 1250⟩
    tWit := ⟨1323, 2000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G1 : SupportHGroupSpec :=
  { hLo := ⟨5699, 6250⟩
    hHi := ⟨11949, 12500⟩
    subcells := [supCol3N5S14G1B0, supCol3N5S14G1B1, supCol3N5S14G1B2, supCol3N5S14G1B3, supCol3N5S14G1B4, supCol3N5S14G1B5, supCol3N5S14G1B6] }

def supCol3N5S14G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨29363, 100000⟩
    sWit := ⟨3967, 5000⟩
    tWit := ⟨3967, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S14G2 : SupportHGroupSpec :=
  { hLo := ⟨11949, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S14G2B0] }

def supCol3N5Strip14 : SupportStripSpec :=
  { rhoLo := ⟨97, 80⟩
    rhoHi := ⟨777, 640⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨931957683, 1000000000⟩
    bRhoHiHi := ⟨232989421, 250000000⟩
    bRhoLoHi := ⟨932430949, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S14G0, supCol3N5S14G1, supCol3N5S14G2] }

def supCol3N5S15G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨11609, 25000⟩
    sWit := ⟨1889, 2500⟩
    tWit := ⟨1889, 2500⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨4769, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4769, 51200⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨5903, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5903, 51200⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨7037, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7037, 51200⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨8171, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8171, 51200⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨1861, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 10240⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨10439, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10439, 51200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨11573, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11573, 51200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨12707, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12707, 51200⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨13841, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13841, 51200⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨599, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 2048⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨421, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 800⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S15G0 : SupportHGroupSpec :=
  { hLo := ⟨41131, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S15G0B0] }

def supCol3N5Strip15 : SupportStripSpec :=
  { rhoLo := ⟨777, 640⟩
    rhoHi := ⟨389, 320⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨931484753, 1000000000⟩
    bRhoHiHi := ⟨465742377, 500000000⟩
    bRhoLoHi := ⟨232989421, 250000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S15G0] }

def supCol3N5S16G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2067, 6250⟩
    sWit := ⟨1127, 1250⟩
    tWit := ⟨1127, 1250⟩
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
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨365, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨367, 512⟩, tR := ⟨2713, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2713, 3584⟩, tR := ⟨2857, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2857, 3584⟩, tR := ⟨3001, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3001, 3584⟩, tR := ⟨3145, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3145, 3584⟩, tR := ⟨3289, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3289, 3584⟩, tR := ⟨3433, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3433, 3584⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G0 : SupportHGroupSpec :=
  { hLo := ⟨82051, 100000⟩
    hHi := ⟨182051, 200000⟩
    subcells := [supCol3N5S16G0B0] }

def supCol3N5S16G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2311, 12500⟩
    sWit := ⟨9103, 10000⟩
    tWit := ⟨9103, 10000⟩
    c := ⟨117, 40⟩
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
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17333949759, 549755813888⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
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

def supCol3N5S16G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨2311, 12500⟩
    betaHi := ⟨6933, 25000⟩
    sWit := ⟨4851, 5000⟩
    tWit := ⟨229, 250⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨46005306541, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨10261777675, 549755813888⟩)), .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨6933, 25000⟩
    betaHi := ⟨16177, 50000⟩
    sWit := ⟨11973, 10000⟩
    tWit := ⟨397, 500⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨16177, 50000⟩
    betaHi := ⟨6933, 20000⟩
    sWit := ⟨3317, 2500⟩
    tWit := ⟨459, 625⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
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
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨6933, 20000⟩
    betaHi := ⟨71641, 200000⟩
    sWit := ⟨349, 250⟩
    tWit := ⟨141, 200⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G1B5 : SupportSubcellSpec :=
  { betaLo := ⟨71641, 200000⟩
    betaHi := ⟨2311, 6250⟩
    sWit := ⟨7123, 5000⟩
    tWit := ⟨277, 400⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G1 : SupportHGroupSpec :=
  { hLo := ⟨182051, 200000⟩
    hHi := ⟨746153, 800000⟩
    subcells := [supCol3N5S16G1B0, supCol3N5S16G1B1, supCol3N5S16G1B2, supCol3N5S16G1B3, supCol3N5S16G1B4, supCol3N5S16G1B5] }

def supCol3N5S16G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9017, 50000⟩
    sWit := ⟨4389, 5000⟩
    tWit := ⟨4389, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨46005306541, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1316963437, 34359738368⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G2B1 : SupportSubcellSpec :=
  { betaLo := ⟨9017, 50000⟩
    betaHi := ⟨27051, 100000⟩
    sWit := ⟨4561, 5000⟩
    tWit := ⟨4487, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G2B2 : SupportSubcellSpec :=
  { betaLo := ⟨27051, 100000⟩
    betaHi := ⟨63119, 200000⟩
    sWit := ⟨11183, 10000⟩
    tWit := ⟨7817, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨1313, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1313, 2400⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G2B3 : SupportSubcellSpec :=
  { betaLo := ⟨63119, 200000⟩
    betaHi := ⟨27051, 80000⟩
    sWit := ⟨6173, 5000⟩
    tWit := ⟨7251, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G2B4 : SupportSubcellSpec :=
  { betaLo := ⟨27051, 80000⟩
    betaHi := ⟨9017, 25000⟩
    sWit := ⟨12833, 10000⟩
    tWit := ⟨7011, 10000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨803, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨803, 1400⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨1385, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1385, 2048⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1467, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G2 : SupportHGroupSpec :=
  { hLo := ⟨746153, 800000⟩
    hHi := ⟨382051, 400000⟩
    subcells := [supCol3N5S16G2B0, supCol3N5S16G2B1, supCol3N5S16G2B2, supCol3N5S16G2B3, supCol3N5S16G2B4] }

def supCol3N5S16G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1481, 5000⟩
    sWit := ⟨7901, 10000⟩
    tWit := ⟨7901, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8143, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8143, 12800⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨713, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S16G3 : SupportHGroupSpec :=
  { hLo := ⟨382051, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S16G3B0] }

def supCol3N5Strip16 : SupportStripSpec :=
  { rhoLo := ⟨389, 320⟩
    rhoHi := ⟨39, 32⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨930539897, 1000000000⟩
    bRhoHiHi := ⟨465269949, 500000000⟩
    bRhoLoHi := ⟨465742377, 500000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S16G0, supCol3N5S16G1, supCol3N5S16G2, supCol3N5S16G3] }

def supCol3N5S17G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1472, 3125⟩
    sWit := ⟨1877, 2500⟩
    tWit := ⟨1877, 2500⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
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
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16261, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16261, 25600⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨89, 128⟩, tR := ⟨733, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨733, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S17G0 : SupportHGroupSpec :=
  { hLo := ⟨81841, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S17G0B0] }

def supCol3N5Strip17 : SupportStripSpec :=
  { rhoLo := ⟨39, 32⟩
    rhoHi := ⟨391, 320⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨929596377, 1000000000⟩
    bRhoHiHi := ⟨464798189, 500000000⟩
    bRhoLoHi := ⟨465269949, 500000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S17G0] }

def supCol3N5S18G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9487, 20000⟩
    sWit := ⟨1871, 2500⟩
    tWit := ⟨1871, 2500⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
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
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16261, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16261, 25600⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨691, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨691, 1024⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨89, 128⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S18G0 : SupportHGroupSpec :=
  { hLo := ⟨2551, 3125⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S18G0B0] }

def supCol3N5Strip18 : SupportStripSpec :=
  { rhoLo := ⟨391, 320⟩
    rhoHi := ⟨49, 40⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨464327097, 500000000⟩
    bRhoHiHi := ⟨185730839, 200000000⟩
    bRhoLoHi := ⟨464798189, 500000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S18G0] }

def supCol3N5S19G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8501, 25000⟩
    sWit := ⟨897, 1000⟩
    tWit := ⟨897, 1000⟩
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
      { tL := ⟨191, 350⟩, tR := ⟨102, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨15085149645, 549755813888⟩)), .exact) },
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

def supCol3N5S19G0 : SupportHGroupSpec :=
  { hLo := ⟨40609, 50000⟩
    hHi := ⟨90609, 100000⟩
    subcells := [supCol3N5S19G0B0] }

def supCol3N5S19G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨19009, 100000⟩
    sWit := ⟨9053, 10000⟩
    tWit := ⟨9053, 10000⟩
    c := ⟨117, 40⟩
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
      { tL := ⟨161, 300⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1209925801, 34359738368⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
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

def supCol3N5S19G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨19009, 100000⟩
    betaHi := ⟨57027, 200000⟩
    sWit := ⟨9631, 10000⟩
    tWit := ⟨4571, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨26253492131, 1099511627776⟩)), .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨57027, 200000⟩
    betaHi := ⟨133063, 400000⟩
    sWit := ⟨11999, 10000⟩
    tWit := ⟨1577, 2000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨133063, 400000⟩
    betaHi := ⟨57027, 160000⟩
    sWit := ⟨2671, 2000⟩
    tWit := ⟨909, 1250⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨89, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨57027, 160000⟩
    betaHi := ⟨19009, 50000⟩
    sWit := ⟨3483, 2500⟩
    tWit := ⟨1753, 2500⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨543, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨543, 1400⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨1379, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1379, 2048⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨1465, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1465, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G1 : SupportHGroupSpec :=
  { hLo := ⟨90609, 100000⟩
    hHi := ⟨371827, 400000⟩
    subcells := [supCol3N5S19G1B0, supCol3N5S19G1B1, supCol3N5S19G1B2, supCol3N5S19G1B3, supCol3N5S19G1B4] }

def supCol3N5S19G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18433, 50000⟩
    sWit := ⟨4117, 5000⟩
    tWit := ⟨4117, 5000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨829, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨829, 1400⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨171, 280⟩, smooth := some (.line, .exact) },
      { tL := ⟨171, 280⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨1379, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1379, 2048⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨1465, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1465, 2048⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨9361, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9361, 12288⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨3297, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3297, 4096⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨10421, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10421, 12288⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨3827, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3827, 4096⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G2 : SupportHGroupSpec :=
  { hLo := ⟨371827, 400000⟩
    hHi := ⟨190609, 200000⟩
    subcells := [supCol3N5S19G2B0] }

def supCol3N5S19G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30283, 100000⟩
    sWit := ⟨1563, 2000⟩
    tWit := ⟨1563, 2000⟩
    c := ⟨57, 20⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨1363, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1363, 2400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨471, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨471, 800⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨5571, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5571, 7168⟩, tR := ⟨1459, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1459, 1792⟩, tR := ⟨6101, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6101, 7168⟩, tR := ⟨3183, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3183, 3584⟩, tR := ⟨6631, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6631, 7168⟩, tR := ⟨431, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 448⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S19G3 : SupportHGroupSpec :=
  { hLo := ⟨190609, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S19G3B0] }

def supCol3N5Strip19 : SupportStripSpec :=
  { rhoLo := ⟨49, 40⟩
    rhoHi := ⟨197, 160⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨463386913, 500000000⟩
    bRhoHiHi := ⟨926773827, 1000000000⟩
    bRhoLoHi := ⟨185730839, 200000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S19G0, supCol3N5S19G1, supCol3N5S19G2, supCol3N5S19G3] }

def supCol3N5S20G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24367, 50000⟩
    sWit := ⟨739, 1000⟩
    tWit := ⟨739, 1000⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16211, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16211, 25600⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨183, 256⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨10951, 12288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10951, 12288⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S20G0 : SupportHGroupSpec :=
  { hLo := ⟨10101, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S20G0B0] }

def supCol3N5Strip20 : SupportStripSpec :=
  { rhoLo := ⟨197, 160⟩
    rhoHi := ⟨99, 80⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨462449391, 500000000⟩
    bRhoHiHi := ⟨924898783, 1000000000⟩
    bRhoLoHi := ⟨926773827, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S20G0] }

def supCol3N5S21G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨12343, 25000⟩
    sWit := ⟨459, 625⟩
    tWit := ⟨459, 625⟩
    c := ⟨57, 20⟩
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
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16211, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16211, 25600⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨377, 512⟩, tR := ⟨189, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨189, 256⟩, tR := ⟨379, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨379, 512⟩, tR := ⟨4813, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4813, 6144⟩, tR := ⟨2539, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2539, 3072⟩, tR := ⟨1781, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1781, 2048⟩, tR := ⟨701, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨701, 768⟩, tR := ⟨5873, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5873, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S21G0 : SupportHGroupSpec :=
  { hLo := ⟨40201, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S21G0B0] }

def supCol3N5Strip21 : SupportStripSpec :=
  { rhoLo := ⟨99, 80⟩
    rhoHi := ⟨199, 160⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨923029047, 1000000000⟩
    bRhoHiHi := ⟨115378631, 125000000⟩
    bRhoLoHi := ⟨924898783, 1000000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S21G0] }

def supCol3N5S22G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1, 2⟩
    sWit := ⟨7297, 10000⟩
    tWit := ⟨7297, 10000⟩
    c := ⟨113, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨1463, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨1463, 2400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16261, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16261, 25600⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨179, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨179, 256⟩, tR := ⟨381, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨381, 512⟩, tR := ⟨191, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨191, 256⟩, tR := ⟨383, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨383, 512⟩, tR := ⟨4853, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4853, 6144⟩, tR := ⟨2555, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2555, 3072⟩, tR := ⟨1789, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1789, 2048⟩, tR := ⟨703, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨703, 768⟩, tR := ⟨5881, 6144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5881, 6144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S22G0 : SupportHGroupSpec :=
  { hLo := ⟨4, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S22G0B0] }

def supCol3N5Strip22 : SupportStripSpec :=
  { rhoLo := ⟨199, 160⟩
    rhoHi := ⟨5, 4⟩
    R := ⟨13, 5⟩
    bRhoHiLo := ⟨921164609, 1000000000⟩
    bRhoHiHi := ⟨92116461, 100000000⟩
    bRhoLoHi := ⟨115378631, 125000000⟩
    sRhoLo := ⟨13, 5⟩
    hGroups := [supCol3N5S22G0] }

def supCol3N5S23G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨50929, 100000⟩
    sWit := ⟨3821, 5000⟩
    tWit := ⟨3821, 5000⟩
    c := ⟨113, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨2501, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2501, 51200⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨727, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 10240⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨16109, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16109, 51200⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨17243, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17243, 51200⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37321, 102400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨37321, 102400⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨469, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨469, 1200⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨173, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨173, 400⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S23G0 : SupportHGroupSpec :=
  { hLo := ⟨19851, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S23G0B0] }

def supCol3N5Strip23 : SupportStripSpec :=
  { rhoLo := ⟨5, 4⟩
    rhoHi := ⟨403, 320⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨7174827, 7812500⟩
    bRhoHiHi := ⟨918377857, 1000000000⟩
    bRhoLoHi := ⟨92116461, 100000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S23G0] }

def supCol3N5S24G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨25921, 50000⟩
    sWit := ⟨7583, 10000⟩
    tWit := ⟨7583, 10000⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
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
      { tL := ⟨31, 50⟩, tR := ⟨16211, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16211, 25600⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨5783, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5783, 8192⟩, tR := ⟨3063, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3063, 4096⟩, tR := ⟨6469, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6469, 8192⟩, tR := ⟨1703, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1703, 2048⟩, tR := ⟨7155, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7155, 8192⟩, tR := ⟨3749, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3749, 4096⟩, tR := ⟨7841, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7841, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S24G0 : SupportHGroupSpec :=
  { hLo := ⟨78817, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S24G0B0] }

def supCol3N5Strip24 : SupportStripSpec :=
  { rhoLo := ⟨403, 320⟩
    rhoHi := ⟨203, 160⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨228900737, 250000000⟩
    bRhoHiHi := ⟨915602949, 1000000000⟩
    bRhoLoHi := ⟨918377857, 1000000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S24G0] }

def supCol3N5S25G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18957, 50000⟩
    sWit := ⟨4579, 5000⟩
    tWit := ⟨4579, 5000⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4059, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4059, 6400⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G0 : SupportHGroupSpec :=
  { hLo := ⟨77669, 100000⟩
    hHi := ⟨177669, 200000⟩
    subcells := [supCol3N5S25G0B0] }

def supCol3N5S25G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4239, 20000⟩
    sWit := ⟨573, 625⟩
    tWit := ⟨573, 625⟩
    c := ⟨113, 40⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨19862843045, 549755813888⟩)), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16211, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16211, 25600⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨4239, 20000⟩
    betaHi := ⟨12717, 40000⟩
    sWit := ⟨2013, 2000⟩
    tWit := ⟨2249, 2500⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨161, 300⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨12717, 40000⟩
    betaHi := ⟨29673, 80000⟩
    sWit := ⟨12567, 10000⟩
    tWit := ⟨3811, 5000⟩
    c := ⟨113, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨29673, 80000⟩
    betaHi := ⟨4239, 10000⟩
    sWit := ⟨858, 625⟩
    tWit := ⟨439, 625⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .poly4) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨517, 1400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨517, 1400⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16161, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16161, 25600⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨11223, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11223, 16384⟩, tR := ⟨5783, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5783, 8192⟩, tR := ⟨11909, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11909, 16384⟩, tR := ⟨3063, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3063, 4096⟩, tR := ⟨12595, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12595, 16384⟩, tR := ⟨6469, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6469, 8192⟩, tR := ⟨1703, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1703, 2048⟩, tR := ⟨13967, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13967, 16384⟩, tR := ⟨7155, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7155, 8192⟩, tR := ⟨14653, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14653, 16384⟩, tR := ⟨3749, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3749, 4096⟩, tR := ⟨15339, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15339, 16384⟩, tR := ⟨7841, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7841, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G1 : SupportHGroupSpec :=
  { hLo := ⟨177669, 200000⟩
    hHi := ⟨733007, 800000⟩
    subcells := [supCol3N5S25G1B0, supCol3N5S25G1B1, supCol3N5S25G1B2, supCol3N5S25G1B3] }

def supCol3N5S25G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40059, 100000⟩
    sWit := ⟨4173, 5000⟩
    tWit := ⟨4173, 5000⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨15677, 51200⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨16779, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16779, 51200⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨53, 140⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 140⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨291, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨291, 700⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨317, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨317, 700⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16161, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16161, 25600⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨11223, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11223, 16384⟩, tR := ⟨5783, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5783, 8192⟩, tR := ⟨3063, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3063, 4096⟩, tR := ⟨6469, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6469, 8192⟩, tR := ⟨1703, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1703, 2048⟩, tR := ⟨13967, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13967, 16384⟩, tR := ⟨7155, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7155, 8192⟩, tR := ⟨14653, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14653, 16384⟩, tR := ⟨3749, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3749, 4096⟩, tR := ⟨7841, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7841, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G2 : SupportHGroupSpec :=
  { hLo := ⟨733007, 800000⟩
    hHi := ⟨377669, 400000⟩
    subcells := [supCol3N5S25G2B0] }

def supCol3N5S25G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨16473, 50000⟩
    sWit := ⟨1959, 2500⟩
    tWit := ⟨1959, 2500⟩
    c := ⟨113, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨6463, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6463, 9216⟩, tR := ⟨3403, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 4608⟩, tR := ⟨2383, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2383, 3072⟩, tR := ⟨1873, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1873, 2304⟩, tR := ⟨7835, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 9216⟩, tR := ⟨1363, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1363, 1536⟩, tR := ⟨8521, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8521, 9216⟩, tR := ⟨277, 288⟩, smooth := some (.curve, .upper) },
      { tL := ⟨277, 288⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S25G3 : SupportHGroupSpec :=
  { hLo := ⟨377669, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S25G3B0] }

def supCol3N5Strip25 : SupportStripSpec :=
  { rhoLo := ⟨203, 160⟩
    rhoHi := ⟨103, 80⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨910088493, 1000000000⟩
    bRhoHiHi := ⟨455044247, 500000000⟩
    bRhoLoHi := ⟨915602949, 1000000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S25G0, supCol3N5S25G1, supCol3N5S25G2, supCol3N5S25G3] }

def supCol3N5S26G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2767, 5000⟩
    sWit := ⟨919, 1250⟩
    tWit := ⟨919, 1250⟩
    c := ⟨113, 40⟩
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
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨17881, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17881, 51200⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨5783, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5783, 8192⟩, tR := ⟨3063, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3063, 4096⟩, tR := ⟨6469, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6469, 8192⟩, tR := ⟨1703, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1703, 2048⟩, tR := ⟨7155, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7155, 8192⟩, tR := ⟨3749, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3749, 4096⟩, tR := ⟨7841, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7841, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S26G0 : SupportHGroupSpec :=
  { hLo := ⟨15311, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S26G0B0] }

def supCol3N5Strip26 : SupportStripSpec :=
  { rhoLo := ⟨103, 80⟩
    rhoHi := ⟨209, 160⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨226155223, 250000000⟩
    bRhoHiHi := ⟨904620893, 1000000000⟩
    bRhoLoHi := ⟨455044247, 500000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S26G0] }

def supCol3N5S27G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨57009, 100000⟩
    sWit := ⟨181, 250⟩
    tWit := ⟨181, 250⟩
    c := ⟨14, 5⟩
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
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨341, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨5825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5825, 8192⟩, tR := ⟨3081, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3081, 4096⟩, tR := ⟨6499, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6499, 8192⟩, tR := ⟨1709, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1709, 2048⟩, tR := ⟨7173, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7173, 8192⟩, tR := ⟨3755, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3755, 4096⟩, tR := ⟨7847, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7847, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S27G0 : SupportHGroupSpec :=
  { hLo := ⟨75471, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S27G0B0] }

def supCol3N5Strip27 : SupportStripSpec :=
  { rhoLo := ⟨209, 160⟩
    rhoHi := ⟨53, 40⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨179839959, 200000000⟩
    bRhoHiHi := ⟨224799949, 250000000⟩
    bRhoLoHi := ⟨904620893, 1000000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S27G0] }

def supCol3N5S28G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨58631, 100000⟩
    sWit := ⟨7129, 10000⟩
    tWit := ⟨7129, 10000⟩
    c := ⟨14, 5⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨341, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨5825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5825, 8192⟩, tR := ⟨3081, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3081, 4096⟩, tR := ⟨6499, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6499, 8192⟩, tR := ⟨1709, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1709, 2048⟩, tR := ⟨7173, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7173, 8192⟩, tR := ⟨3755, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3755, 4096⟩, tR := ⟨7847, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7847, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S28G0 : SupportHGroupSpec :=
  { hLo := ⟨37209, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S28G0B0] }

def supCol3N5Strip28 : SupportStripSpec :=
  { rhoLo := ⟨53, 40⟩
    rhoHi := ⟨43, 32⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨55864053, 62500000⟩
    bRhoHiHi := ⟨893824849, 1000000000⟩
    bRhoLoHi := ⟨224799949, 250000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S28G0] }

def supCol3N5S29G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3763, 6250⟩
    sWit := ⟨7019, 10000⟩
    tWit := ⟨7019, 10000⟩
    c := ⟨111, 40⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨139, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨139, 350⟩, tR := ⟨76, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨76, 175⟩, tR := ⟨33, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨33, 70⟩, tR := ⟨49, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 100⟩, tR := ⟨89, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 175⟩, tR := ⟨369, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨369, 700⟩, tR := ⟨191, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 350⟩, tR := ⟨79, 140⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 140⟩, tR := ⟨102, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨102, 175⟩, tR := ⟨421, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨421, 700⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨5867, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5867, 8192⟩, tR := ⟨3099, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3099, 4096⟩, tR := ⟨6529, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6529, 8192⟩, tR := ⟨1715, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1715, 2048⟩, tR := ⟨7191, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7191, 8192⟩, tR := ⟨3761, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3761, 4096⟩, tR := ⟨7853, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7853, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S29G0 : SupportHGroupSpec :=
  { hLo := ⟨36697, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S29G0B0] }

def supCol3N5Strip29 : SupportStripSpec :=
  { rhoLo := ⟨43, 32⟩
    rhoHi := ⟨109, 80⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨888495699, 1000000000⟩
    bRhoHiHi := ⟨8884957, 10000000⟩
    bRhoLoHi := ⟨893824849, 1000000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S29G0] }

def supCol3N5S30G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨31623, 50000⟩
    sWit := ⟨1701, 2500⟩
    tWit := ⟨1701, 2500⟩
    c := ⟨11, 4⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1367, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1367, 51200⟩, tR := ⟨967, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨967, 25600⟩, tR := ⟨767, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨767, 12800⟩, tR := ⟨2101, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2101, 25600⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨647, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 5120⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨4369, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4369, 25600⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨5503, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5503, 25600⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨6637, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6637, 25600⟩, tR := ⟨1801, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1801, 6400⟩, tR := ⟨7771, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7771, 25600⟩, tR := ⟨4169, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4169, 12800⟩, tR := ⟨1781, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1781, 5120⟩, tR := ⟨18377, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18377, 51200⟩, tR := ⟨37, 100⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨349, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨175, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨175, 256⟩, tR := ⟨5923, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5923, 8192⟩, tR := ⟨3123, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3123, 4096⟩, tR := ⟨6569, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6569, 8192⟩, tR := ⟨1723, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1723, 2048⟩, tR := ⟨7215, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7215, 8192⟩, tR := ⟨3769, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3769, 4096⟩, tR := ⟨7861, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7861, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S30G0 : SupportHGroupSpec :=
  { hLo := ⟨17857, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S30G0B0] }

def supCol3N5Strip30 : SupportStripSpec :=
  { rhoLo := ⟨109, 80⟩
    rhoHi := ⟨7, 5⟩
    R := ⟨117, 40⟩
    bRhoHiLo := ⟨877973383, 1000000000⟩
    bRhoHiHi := ⟨109746673, 125000000⟩
    bRhoLoHi := ⟨8884957, 10000000⟩
    sRhoLo := ⟨117, 40⟩
    hGroups := [supCol3N5S30G0] }

def supCol3N5S31G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨65193, 100000⟩
    sWit := ⟨867, 1250⟩
    tWit := ⟨867, 1250⟩
    c := ⟨109, 40⟩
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
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨606921183, 274877906944⟩)) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨569, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨569, 1200⟩, tR := ⟨99, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨2101, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2101, 3072⟩, tR := ⟨1111, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1111, 1536⟩, tR := ⟨781, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨781, 1024⟩, tR := ⟨77, 96⟩, smooth := some (.curve, .upper) },
      { tL := ⟨77, 96⟩, tR := ⟨2585, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2585, 3072⟩, tR := ⟨451, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨451, 512⟩, tR := ⟨2827, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2827, 3072⟩, tR := ⟨737, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨737, 768⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S31G0 : SupportHGroupSpec :=
  { hLo := ⟨2807, 4000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S31G0B0] }

def supCol3N5Strip31 : SupportStripSpec :=
  { rhoLo := ⟨7, 5⟩
    rhoHi := ⟨57, 40⟩
    R := ⟨25, 8⟩
    bRhoHiLo := ⟨435529049, 500000000⟩
    bRhoHiHi := ⟨871058099, 1000000000⟩
    bRhoLoHi := ⟨109746673, 125000000⟩
    sRhoLo := ⟨25, 8⟩
    hGroups := [supCol3N5S31G0] }

def supCol3N5S32G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨67083, 100000⟩
    sWit := ⟨851, 1250⟩
    tWit := ⟨851, 1250⟩
    c := ⟨27, 10⟩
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
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨405735625, 274877906944⟩)) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1110752321, 549755813888⟩)) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1498727047, 549755813888⟩)) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨247, 600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨247, 600⟩, tR := ⟨34, 75⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨34, 75⟩, tR := ⟨99, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 200⟩, tR := ⟨619, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨619, 1200⟩, tR := ⟨161, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 300⟩, tR := ⟨223, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 400⟩, tR := ⟨347, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 600⟩, tR := ⟨719, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨719, 1200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨2117, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2117, 3072⟩, tR := ⟨559, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨559, 768⟩, tR := ⟨785, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨785, 1024⟩, tR := ⟨1237, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1237, 1536⟩, tR := ⟨2593, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2593, 3072⟩, tR := ⟨113, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨113, 128⟩, tR := ⟨2831, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2831, 3072⟩, tR := ⟨1475, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1475, 1536⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S32G0 : SupportHGroupSpec :=
  { hLo := ⟨13793, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S32G0B0] }

def supCol3N5Strip32 : SupportStripSpec :=
  { rhoLo := ⟨57, 40⟩
    rhoHi := ⟨29, 20⟩
    R := ⟨25, 8⟩
    bRhoHiLo := ⟨864221507, 1000000000⟩
    bRhoHiHi := ⟨216055377, 250000000⟩
    bRhoLoHi := ⟨871058099, 1000000000⟩
    sRhoLo := ⟨25, 8⟩
    hGroups := [supCol3N5S32G0] }

def supCol3N5S33G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨70711, 100000⟩
    sWit := ⟨1639, 2500⟩
    tWit := ⟨1639, 2500⟩
    c := ⟨13, 5⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨663, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨5647, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5647, 25600⟩, tR := ⟨623, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 2560⟩, tR := ⟨6813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7979, 25600⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨19, 50⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨5867, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5867, 8192⟩, tR := ⟨3099, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3099, 4096⟩, tR := ⟨6529, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6529, 8192⟩, tR := ⟨1715, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1715, 2048⟩, tR := ⟨7191, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7191, 8192⟩, tR := ⟨3761, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3761, 4096⟩, tR := ⟨7853, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7853, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S33G0 : SupportHGroupSpec :=
  { hLo := ⟨33333, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S33G0B0] }

def supCol3N5Strip33 : SupportStripSpec :=
  { rhoLo := ⟨29, 20⟩
    rhoHi := ⟨3, 2⟩
    R := ⟨25, 8⟩
    bRhoHiLo := ⟨850781059, 1000000000⟩
    bRhoHiHi := ⟨42539053, 50000000⟩
    bRhoLoHi := ⟨216055377, 250000000⟩
    sRhoLo := ⟨25, 8⟩
    hGroups := [supCol3N5S33G0] }

def supCol3N5S34G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37081, 50000⟩
    sWit := ⟨823, 1250⟩
    tWit := ⟨823, 1250⟩
    c := ⟨103, 40⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨663, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1481398601, 1099511627776⟩)) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1013130939, 549755813888⟩)) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7979, 25600⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨19, 50⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨3, 5⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 5⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S34G0 : SupportHGroupSpec :=
  { hLo := ⟨16129, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S34G0B0] }

def supCol3N5Strip34 : SupportStripSpec :=
  { rhoLo := ⟨3, 2⟩
    rhoHi := ⟨31, 20⟩
    R := ⟨133, 40⟩
    bRhoHiLo := ⟨418822671, 500000000⟩
    bRhoHiHi := ⟨837645343, 1000000000⟩
    bRhoLoHi := ⟨42539053, 50000000⟩
    sRhoLo := ⟨1600781, 500000⟩
    hGroups := [supCol3N5S34G0] }

def supCol3N5S35G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3873, 5000⟩
    sWit := ⟨159, 250⟩
    tWit := ⟨159, 250⟩
    c := ⟨51, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1995080147, 1099511627776⟩)) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1368450209, 549755813888⟩)) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨1560108341, 549755813888⟩)) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨2997852331, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨21, 50⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨21, 50⟩, tR := ⟨23, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨23, 50⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨27, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 50⟩, tR := ⟨29, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 50⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S35G0 : SupportHGroupSpec :=
  { hLo := ⟨5, 8⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S35G0B0] }

def supCol3N5Strip35 : SupportStripSpec :=
  { rhoLo := ⟨31, 20⟩
    rhoHi := ⟨8, 5⟩
    R := ⟨133, 40⟩
    bRhoHiLo := ⟨644381, 781250⟩
    bRhoHiHi := ⟨824807681, 1000000000⟩
    bRhoLoHi := ⟨837645343, 1000000000⟩
    sRhoLo := ⟨322529, 100000⟩
    hGroups := [supCol3N5S35G0] }

def supCol3N5S36G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨39771, 50000⟩
    sWit := ⟨399, 625⟩
    tWit := ⟨399, 625⟩
    c := ⟨5, 2⟩
    tau := ⟨39, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨999, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨173619631, 1099511627776⟩)) },
      { tL := ⟨999, 25600⟩, tR := ⟨799, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨799, 12800⟩, tR := ⟨699, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨699, 6400⟩, tR := ⟨1997, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1997, 12800⟩, tR := ⟨649, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨649, 3200⟩, tR := ⟨639, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨639, 2560⟩, tR := ⟨1897, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2064635305, 549755813888⟩)) },
      { tL := ⟨1897, 6400⟩, tR := ⟨4393, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨518996113, 137438953472⟩)) },
      { tL := ⟨4393, 12800⟩, tR := ⟨39, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨3484645523, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨39, 100⟩, tR := ⟨257, 600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨257, 600⟩, tR := ⟨7, 15⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 15⟩, tR := ⟨101, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 200⟩, tR := ⟨163, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 300⟩, tR := ⟨349, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨349, 600⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨319, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨319, 512⟩, tR := ⟨5, 8⟩, smooth := some (.line, .upper) },
      { tL := ⟨5, 8⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨6335, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6335, 9216⟩, tR := ⟨3347, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3347, 4608⟩, tR := ⟨2351, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2351, 3072⟩, tR := ⟨1853, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1853, 2304⟩, tR := ⟨7771, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7771, 9216⟩, tR := ⟨1355, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1355, 1536⟩, tR := ⟨8489, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8489, 9216⟩, tR := ⟨553, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨553, 576⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S36G0 : SupportHGroupSpec :=
  { hLo := ⟨30303, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S36G0B0] }

def supCol3N5Strip36 : SupportStripSpec :=
  { rhoLo := ⟨8, 5⟩
    rhoHi := ⟨33, 20⟩
    R := ⟨7, 2⟩
    bRhoHiLo := ⟨812261433, 1000000000⟩
    bRhoHiHi := ⟨406130717, 500000000⟩
    bRhoLoHi := ⟨824807681, 1000000000⟩
    sRhoLo := ⟨649923, 200000⟩
    hGroups := [supCol3N5S36G0] }

def supCol3N5S37G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8087, 10000⟩
    sWit := ⟨3099, 5000⟩
    tWit := ⟨3099, 5000⟩
    c := ⟨49, 20⟩
    tau := ⟨39, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨799, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨160810945, 274877906944⟩)) },
      { tL := ⟨799, 12800⟩, tR := ⟨699, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨699, 6400⟩, tR := ⟨1997, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1997, 12800⟩, tR := ⟨649, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨649, 3200⟩, tR := ⟨639, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨639, 2560⟩, tR := ⟨1897, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2502104315, 549755813888⟩)) },
      { tL := ⟨1897, 6400⟩, tR := ⟨4393, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4393, 12800⟩, tR := ⟨39, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd (.const ⟨4667166315, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨39, 100⟩, tR := ⟨257, 600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨257, 600⟩, tR := ⟨7, 15⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 15⟩, tR := ⟨101, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 200⟩, tR := ⟨163, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 300⟩, tR := ⟨349, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨349, 600⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨2117, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2117, 3072⟩, tR := ⟨559, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨559, 768⟩, tR := ⟨785, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨785, 1024⟩, tR := ⟨1237, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1237, 1536⟩, tR := ⟨2593, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2593, 3072⟩, tR := ⟨113, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨113, 128⟩, tR := ⟨2831, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2831, 3072⟩, tR := ⟨1475, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1475, 1536⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S37G0 : SupportHGroupSpec :=
  { hLo := ⟨58823, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S37G0B0] }

def supCol3N5Strip37 : SupportStripSpec :=
  { rhoLo := ⟨33, 20⟩
    rhoHi := ⟨17, 10⟩
    R := ⟨7, 2⟩
    bRhoHiLo := ⟨4, 5⟩
    bRhoHiHi := ⟨4, 5⟩
    bRhoLoHi := ⟨406130717, 500000000⟩
    sRhoLo := ⟨1637261, 500000⟩
    hGroups := [supCol3N5S37G0] }

def supCol3N5S38G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨41257, 50000⟩
    sWit := ⟨313, 500⟩
    tWit := ⟨313, 500⟩
    c := ⟨19, 8⟩
    tau := ⟨2, 5⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨203, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨258495027, 1099511627776⟩)) },
      { tL := ⟨203, 5120⟩, tR := ⟨163, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨163, 2560⟩, tR := ⟨143, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨143, 1280⟩, tR := ⟨409, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨409, 2560⟩, tR := ⟨133, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨133, 640⟩, tR := ⟨131, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨131, 512⟩, tR := ⟨389, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨389, 1280⟩, tR := ⟨901, 2560⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨901, 2560⟩, tR := ⟨2, 5⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨2, 5⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨603, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨603, 1280⟩, tR := ⟨1297, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1297, 2560⟩, tR := ⟨347, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨347, 640⟩, tR := ⟨1479, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1479, 2560⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨6383, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6383, 9216⟩, tR := ⟨421, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨421, 576⟩, tR := ⟨2363, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2363, 3072⟩, tR := ⟨3721, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3721, 4608⟩, tR := ⟨7795, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 9216⟩, tR := ⟨679, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨679, 768⟩, tR := ⟨8501, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8501, 9216⟩, tR := ⟨4427, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4427, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S38G0 : SupportHGroupSpec :=
  { hLo := ⟨56493, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S38G0B0] }

def supCol3N5Strip38 : SupportStripSpec :=
  { rhoLo := ⟨17, 10⟩
    rhoHi := ⟨14161, 8000⟩
    R := ⟨15, 4⟩
    bRhoHiLo := ⟨24477209, 31250000⟩
    bRhoHiHi := ⟨783270689, 1000000000⟩
    bRhoLoHi := ⟨4, 5⟩
    sRhoLo := ⟨33, 10⟩
    hGroups := [supCol3N5S38G0] }

def supCol3N5S39G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨20987, 25000⟩
    sWit := ⟨241, 400⟩
    tWit := ⟨241, 400⟩
    c := ⟨93, 40⟩
    tau := ⟨41, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨831, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨977753305, 1099511627776⟩)) },
      { tL := ⟨831, 12800⟩, tR := ⟨731, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨731, 6400⟩, tR := ⟨2093, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2093, 12800⟩, tR := ⟨681, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨681, 3200⟩, tR := ⟨671, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 2560⟩, tR := ⟨1993, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1993, 6400⟩, tR := ⟨4617, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4617, 12800⟩, tR := ⟨41, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨41, 100⟩, tR := ⟨89, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 200⟩, tR := ⟨12, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨12, 25⟩, tR := ⟨103, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 200⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨117, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨117, 200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨321, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨321, 512⟩, tR := ⟨161, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨161, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨6383, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6383, 9216⟩, tR := ⟨421, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨421, 576⟩, tR := ⟨2363, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2363, 3072⟩, tR := ⟨3721, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3721, 4608⟩, tR := ⟨7795, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 9216⟩, tR := ⟨679, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨679, 768⟩, tR := ⟨8501, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8501, 9216⟩, tR := ⟨4427, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4427, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N5S39G0 : SupportHGroupSpec :=
  { hLo := ⟨2717, 5000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N5S39G0B0] }

def supCol3N5Strip39 : SupportStripSpec :=
  { rhoLo := ⟨14161, 8000⟩
    rhoHi := ⟨7361, 4000⟩
    R := ⟨15, 4⟩
    bRhoHiLo := ⟨767070903, 1000000000⟩
    bRhoHiHi := ⟨95883863, 125000000⟩
    bRhoLoHi := ⟨783270689, 1000000000⟩
    sRhoLo := ⟨1668333, 500000⟩
    hGroups := [supCol3N5S39G0] }

def supCol3N5Cover : SupportCoverSpec :=
  { ns := [5]
    rhoStart := ⟨6, 5⟩
    rhoEnd := ⟨7361, 4000⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N5Strip00, supCol3N5Strip01, supCol3N5Strip02, supCol3N5Strip03, supCol3N5Strip04, supCol3N5Strip05, supCol3N5Strip06, supCol3N5Strip07, supCol3N5Strip08, supCol3N5Strip09, supCol3N5Strip10, supCol3N5Strip11, supCol3N5Strip12, supCol3N5Strip13, supCol3N5Strip14, supCol3N5Strip15, supCol3N5Strip16, supCol3N5Strip17, supCol3N5Strip18, supCol3N5Strip19, supCol3N5Strip20, supCol3N5Strip21, supCol3N5Strip22, supCol3N5Strip23, supCol3N5Strip24, supCol3N5Strip25, supCol3N5Strip26, supCol3N5Strip27, supCol3N5Strip28, supCol3N5Strip29, supCol3N5Strip30, supCol3N5Strip31, supCol3N5Strip32, supCol3N5Strip33, supCol3N5Strip34, supCol3N5Strip35, supCol3N5Strip36, supCol3N5Strip37, supCol3N5Strip38, supCol3N5Strip39] }

end BerryEsseen
