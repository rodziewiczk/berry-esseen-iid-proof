module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `10 ≤ n ≤ 14` on `[23/20, 71/50]` (`R = 3`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N10To14S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨13789, 50000⟩
    sWit := ⟨4763, 5000⟩
    tWit := ⟨4763, 5000⟩
    c := ⟨3, 1⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨313, 2560⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨101, 640⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨293, 1280⟩, tR := ⟨677, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨6163, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6163, 17920⟩, tR := ⟨695, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨695, 1792⟩, tR := ⟨7737, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7737, 17920⟩, tR := ⟨2131, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2131, 4480⟩, tR := ⟨9311, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9311, 17920⟩, tR := ⟨5049, 8960⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨19902236667, 1099511627776⟩)), .exact) },
      { tL := ⟨5049, 8960⟩, tR := ⟨311, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S00G0 : SupportHGroupSpec :=
  { hLo := ⟨86797, 100000⟩
    hHi := ⟨186797, 200000⟩
    subcells := [supCol3N10To14S00G0B0] }

def supCol3N10To14S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2111, 12500⟩
    sWit := ⟨9307, 10000⟩
    tWit := ⟨9307, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4519, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4519, 12800⟩, tR := ⟨507, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨507, 1280⟩, tR := ⟨5621, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨5621, 12800⟩, tR := ⟨1543, 3200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1543, 3200⟩, tR := ⟨6723, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6723, 12800⟩, tR := ⟨3637, 6400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1174951513, 68719476736⟩)), .exact) },
      { tL := ⟨3637, 6400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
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
      { tL := ⟨1679, 2048⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S00G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨2111, 12500⟩
    betaHi := ⟨6333, 25000⟩
    sWit := ⟨10271, 10000⟩
    tWit := ⟨4449, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨5079, 8960⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1314924849, 68719476736⟩)), .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨21113, 35840⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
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
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S00G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨6333, 25000⟩
    betaHi := ⟨27443, 100000⟩
    sWit := ⟨12139, 10000⟩
    tWit := ⟨3897, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨5079, 8960⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1314924849, 68719476736⟩)), .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨10863, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10863, 16384⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S00G1B3 : SupportSubcellSpec :=
  { betaLo := ⟨27443, 100000⟩
    betaHi := ⟨14777, 50000⟩
    sWit := ⟨6247, 5000⟩
    tWit := ⟨7573, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨411, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨411, 20480⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨593, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨593, 20480⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨155, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨155, 4096⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨957, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨957, 20480⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨1139, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1139, 20480⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨5507, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5507, 20480⟩, tR := ⟨2221, 8192⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2221, 8192⟩, tR := ⟨2799, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2799, 10240⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨2981, 10240⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2981, 10240⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨22301, 71680⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨22301, 71680⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨4779, 14336⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4779, 14336⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨14737, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨14737, 35840⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨3585, 7168⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3585, 7168⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨5463, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5463, 10240⟩, tR := ⟨19519, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨19519, 35840⟩, tR := ⟨7967, 14336⟩, smooth := some (.line, .exact) },
      { tL := ⟨7967, 14336⟩, tR := ⟨5079, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8043, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8043, 12800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨10863, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10863, 16384⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨26497, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26497, 32768⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S00G1B4 : SupportSubcellSpec :=
  { betaLo := ⟨14777, 50000⟩
    betaHi := ⟨2111, 6250⟩
    sWit := ⟨12681, 10000⟩
    tWit := ⟨3707, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨411, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨411, 20480⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨593, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨593, 20480⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨155, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨155, 4096⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨957, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨957, 20480⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨1139, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1139, 20480⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨5507, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5507, 20480⟩, tR := ⟨2221, 8192⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2221, 8192⟩, tR := ⟨2799, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2799, 10240⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨2981, 10240⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨2981, 10240⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨22301, 71680⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨22301, 71680⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .poly4 .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨4779, 14336⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4779, 14336⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨14737, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨14737, 35840⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨3585, 7168⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3585, 7168⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨19519, 35840⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17057350111, 1099511627776⟩)), .exact) },
      { tL := ⟨19519, 35840⟩, tR := ⟨7967, 14336⟩, smooth := some (.line, .exact) },
      { tL := ⟨7967, 14336⟩, tR := ⟨5079, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8043, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8043, 12800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨10863, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10863, 16384⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨26497, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26497, 32768⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S00G1 : SupportHGroupSpec :=
  { hLo := ⟨186797, 200000⟩
    hHi := ⟨386797, 400000⟩
    subcells := [supCol3N10To14S00G1B0, supCol3N10To14S00G1B1, supCol3N10To14S00G1B2, supCol3N10To14S00G1B3, supCol3N10To14S00G1B4] }

def supCol3N10To14S00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨25481, 100000⟩
    sWit := ⟨4343, 5000⟩
    tWit := ⟨4343, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨5079, 8960⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨1314924849, 68719476736⟩)), .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨21113, 35840⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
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
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S00G2 : SupportHGroupSpec :=
  { hLo := ⟨386797, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S00G2B0] }

def supCol3N10To14Strip00 : SupportStripSpec :=
  { rhoLo := ⟨23, 20⟩
    rhoHi := ⟨14747, 12800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨950981331, 1000000000⟩
    bRhoHiHi := ⟨237745333, 250000000⟩
    bRhoLoHi := ⟨190327693, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S00G0, supCol3N10To14S00G1, supCol3N10To14S00G2] }

def supCol3N10To14S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨39271, 100000⟩
    sWit := ⟨2101, 2500⟩
    tWit := ⟨2101, 2500⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨411, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨411, 20480⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨593, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨593, 20480⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨5507, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5507, 20480⟩, tR := ⟨2221, 8192⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2221, 8192⟩, tR := ⟨2799, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2799, 10240⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨22301, 71680⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨22301, 71680⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨14737, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨14737, 35840⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨19519, 35840⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17469368859, 1099511627776⟩)), .exact) },
      { tL := ⟨19519, 35840⟩, tR := ⟨7967, 14336⟩, smooth := some (.line, .exact) },
      { tL := ⟨7967, 14336⟩, tR := ⟨5079, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8043, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8043, 12800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨10863, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10863, 16384⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6349, 8192⟩, tR := ⟨13065, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13065, 16384⟩, tR := ⟨1679, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1679, 2048⟩, tR := ⟨13799, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13799, 16384⟩, tR := ⟨27965, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27965, 32768⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨28699, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28699, 32768⟩, tR := ⟨14533, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14533, 16384⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨15267, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15267, 16384⟩, tR := ⟨30901, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30901, 32768⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨16001, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16001, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S01G0 : SupportHGroupSpec :=
  { hLo := ⟨43319, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S01G0B0] }

def supCol3N10To14Strip01 : SupportStripSpec :=
  { rhoLo := ⟨14747, 12800⟩
    rhoHi := ⟨7387, 6400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨950324823, 1000000000⟩
    bRhoHiHi := ⟨118790603, 125000000⟩
    bRhoLoHi := ⟨237745333, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S01G0] }

def supCol3N10To14S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨39539, 100000⟩
    sWit := ⟨8389, 10000⟩
    tWit := ⟨8389, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨14737, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨14737, 35840⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨19519, 35840⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨17886304539, 1099511627776⟩)), .exact) },
      { tL := ⟨19519, 35840⟩, tR := ⟨7967, 14336⟩, smooth := some (.line, .exact) },
      { tL := ⟨7967, 14336⟩, tR := ⟨5079, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨10863, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10863, 16384⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S02G0 : SupportHGroupSpec :=
  { hLo := ⟨1081, 1250⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S02G0B0] }

def supCol3N10To14Strip02 : SupportStripSpec :=
  { rhoLo := ⟨7387, 6400⟩
    rhoHi := ⟨14801, 12800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨949668939, 1000000000⟩
    bRhoHiHi := ⟨47483447, 50000000⟩
    bRhoLoHi := ⟨118790603, 125000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S02G0] }

def supCol3N10To14S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7961, 20000⟩
    sWit := ⟨4187, 5000⟩
    tWit := ⟨4187, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨5079, 8960⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨22605564203, 1099511627776⟩)), .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨5615, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5615, 8192⟩, tR := ⟨11597, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11597, 16384⟩, tR := ⟨2991, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2991, 4096⟩, tR := ⟨12331, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12331, 16384⟩, tR := ⟨6349, 8192⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S03G0 : SupportHGroupSpec :=
  { hLo := ⟨86323, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S03G0B0] }

def supCol3N10To14Strip03 : SupportStripSpec :=
  { rhoLo := ⟨14801, 12800⟩
    rhoHi := ⟨3707, 3200⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨11862671, 12500000⟩
    bRhoHiHi := ⟨949013681, 1000000000⟩
    bRhoLoHi := ⟨47483447, 50000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S03G0] }

def supCol3N10To14S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40331, 100000⟩
    sWit := ⟨1669, 2000⟩
    tWit := ⟨1669, 2000⟩
    c := ⟨119, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨411, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨411, 20480⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨593, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨593, 20480⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨22301, 71680⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨22301, 71680⟩, tR := ⟨11549, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11549, 35840⟩, tR := ⟨6173, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6173, 17920⟩, tR := ⟨13143, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13143, 35840⟩, tR := ⟨697, 1792⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨697, 1792⟩, tR := ⟨14737, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨14737, 35840⟩, tR := ⟨7767, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7767, 17920⟩, tR := ⟨2141, 4480⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2141, 4480⟩, tR := ⟨9361, 17920⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9361, 17920⟩, tR := ⟨19519, 35840⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨19519, 35840⟩, tR := ⟨7967, 14336⟩, smooth := some (.line, .exact) },
      { tL := ⟨7967, 14336⟩, tR := ⟨5079, 8960⟩, smooth := some (.line, .exact) },
      { tL := ⟨5079, 8960⟩, tR := ⟨41429, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨41429, 71680⟩, tR := ⟨21113, 35840⟩, smooth := some (.line, .exact) },
      { tL := ⟨21113, 35840⟩, tR := ⟨43023, 71680⟩, smooth := some (.line, .exact) },
      { tL := ⟨43023, 71680⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨677, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨677, 1024⟩, tR := ⟨175, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨175, 256⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨723, 1024⟩, tR := ⟨373, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨373, 512⟩, tR := ⟨769, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨769, 1024⟩, tR := ⟨99, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨99, 128⟩, tR := ⟨815, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨815, 1024⟩, tR := ⟨419, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨419, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1745, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1745, 2048⟩, tR := ⟨221, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨221, 256⟩, tR := ⟨907, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨907, 1024⟩, tR := ⟨465, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨465, 512⟩, tR := ⟨953, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨953, 1024⟩, tR := ⟨61, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨61, 64⟩, tR := ⟨999, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨999, 1024⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S04G0 : SupportHGroupSpec :=
  { hLo := ⟨86009, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S04G0B0] }

def supCol3N10To14Strip04 : SupportStripSpec :=
  { rhoLo := ⟨3707, 3200⟩
    rhoHi := ⟨7441, 6400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨947705029, 1000000000⟩
    bRhoHiHi := ⟨94770503, 100000000⟩
    bRhoLoHi := ⟨949013681, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S04G0] }

def supCol3N10To14S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40851, 100000⟩
    sWit := ⟨2079, 2500⟩
    tWit := ⟨2079, 2500⟩
    c := ⟨59, 20⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨413, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨413, 1280⟩, tR := ⟨221, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨221, 640⟩, tR := ⟨471, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨471, 1280⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨279, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 640⟩, tR := ⟨77, 160⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨77, 160⟩, tR := ⟨337, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨337, 640⟩, tR := ⟨703, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨703, 1280⟩, tR := ⟨183, 320⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨3707708859, 274877906944⟩)), .exact) },
      { tL := ⟨183, 320⟩, tR := ⟨1493, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2560⟩, tR := ⟨761, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨761, 1280⟩, tR := ⟨1551, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1551, 2560⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨323, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨323, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨12375, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12375, 16384⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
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

def supCol3N10To14S05G0 : SupportHGroupSpec :=
  { hLo := ⟨42849, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S05G0B0] }

def supCol3N10To14Strip05 : SupportStripSpec :=
  { rhoLo := ⟨7441, 6400⟩
    rhoHi := ⟨1867, 1600⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨946398869, 1000000000⟩
    bRhoHiHi := ⟨94639887, 100000000⟩
    bRhoLoHi := ⟨94770503, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S05G0] }

def supCol3N10To14S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨41871, 100000⟩
    sWit := ⟨8259, 10000⟩
    tWit := ⟨8259, 10000⟩
    c := ⟨59, 20⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨411, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨411, 20480⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨593, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨593, 20480⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨155, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨155, 4096⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨957, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨957, 20480⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨1139, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1139, 20480⟩, tR := ⟨123, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 2048⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨797, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨797, 10240⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨979, 10240⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨1161, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1161, 10240⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨1343, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1343, 10240⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨305, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨305, 2048⟩, tR := ⟨101, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨101, 640⟩, tR := ⟨1707, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1707, 10240⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨4233, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4233, 20480⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨2617, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2617, 10240⟩, tR := ⟨1065, 4096⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1065, 4096⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨677, 2560⟩, tR := ⟨5507, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5507, 20480⟩, tR := ⟨2799, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2799, 10240⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨2981, 10240⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) },
      { tL := ⟨2981, 10240⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨797, 2560⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨797, 2560⟩, tR := ⟨413, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨413, 1280⟩, tR := ⟨171, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨171, 512⟩, tR := ⟨221, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨221, 640⟩, tR := ⟨471, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨471, 1280⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨529, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨529, 1280⟩, tR := ⟨279, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 640⟩, tR := ⟨587, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨587, 1280⟩, tR := ⟨77, 160⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨77, 160⟩, tR := ⟨129, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨129, 256⟩, tR := ⟨337, 640⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨337, 640⟩, tR := ⟨1377, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1377, 2560⟩, tR := ⟨703, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨703, 1280⟩, tR := ⟨287, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨287, 512⟩, tR := ⟨183, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨183, 320⟩, tR := ⟨1493, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1493, 2560⟩, tR := ⟨761, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨761, 1280⟩, tR := ⟨1551, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1551, 2560⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨645, 1024⟩, smooth := some (.line, .upper) },
      { tL := ⟨645, 1024⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨10893, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10893, 16384⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨11623, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11623, 16384⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨12353, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12353, 16384⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨13083, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13083, 16384⟩, tR := ⟨26531, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨26531, 32768⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨27261, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27261, 32768⟩, tR := ⟨13813, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13813, 16384⟩, tR := ⟨27991, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨27991, 32768⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨28721, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28721, 32768⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨29451, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29451, 32768⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨30181, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30181, 32768⟩, tR := ⟨15273, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15273, 16384⟩, tR := ⟨30911, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30911, 32768⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨31641, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨31641, 32768⟩, tR := ⟨16003, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16003, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S06G0 : SupportHGroupSpec :=
  { hLo := ⟨85083, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S06G0B0] }

def supCol3N10To14Strip06 : SupportStripSpec :=
  { rhoLo := ⟨1867, 1600⟩
    rhoHi := ⟨3761, 3200⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨943793999, 1000000000⟩
    bRhoHiHi := ⟨471897, 500000⟩
    bRhoLoHi := ⟨94639887, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S06G0] }

def supCol3N10To14S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨30311, 100000⟩
    sWit := ⟨4733, 5000⟩
    tWit := ⟨4733, 5000⟩
    c := ⟨119, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4519, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4519, 12800⟩, tR := ⟨507, 1280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨507, 1280⟩, tR := ⟨5621, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨5621, 12800⟩, tR := ⟨1543, 3200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1543, 3200⟩, tR := ⟨6723, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6723, 12800⟩, tR := ⟨3637, 6400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨13420259721, 549755813888⟩)), .exact) },
      { tL := ⟨3637, 6400⟩, tR := ⟨313, 512⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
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
      { tL := ⟨1679, 2048⟩, tR := ⟨7083, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7083, 8192⟩, tR := ⟨3725, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3725, 4096⟩, tR := ⟨7817, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S07G0 : SupportHGroupSpec :=
  { hLo := ⟨84477, 100000⟩
    hHi := ⟨184477, 200000⟩
    subcells := [supCol3N10To14S07G0B0] }

def supCol3N10To14S07G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37123, 200000⟩
    sWit := ⟨919, 1000⟩
    tWit := ⟨919, 1000⟩
    c := ⟨23, 8⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨127, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨127, 350⟩, tR := ⟨71, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨71, 175⟩, tR := ⟨157, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨157, 350⟩, tR := ⟨86, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨86, 175⟩, tR := ⟨187, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨187, 350⟩, tR := ⟨101, 175⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨33532301369, 1099511627776⟩)), .exact) },
      { tL := ⟨101, 175⟩, tR := ⟨31, 50⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S07G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨37123, 200000⟩
    betaHi := ⟨111369, 400000⟩
    sWit := ⟨2039, 2000⟩
    tWit := ⟨1759, 2000⟩
    c := ⟨23, 8⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨631, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 10240⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨521, 3200⟩, tR := ⟨8807, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8807, 51200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨9749, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9749, 51200⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨10691, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10691, 51200⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨11633, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11633, 51200⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨503, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 2048⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨403, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨18172385985, 549755813888⟩)), .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨341, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨341, 560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S07G1B2 : SupportSubcellSpec :=
  { betaLo := ⟨111369, 400000⟩
    betaHi := ⟨37123, 100000⟩
    sWit := ⟨11707, 10000⟩
    tWit := ⟨486, 625⟩
    c := ⟨23, 8⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2071, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 102400⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨3013, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3013, 102400⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨791, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 20480⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨4897, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4897, 102400⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨5839, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5839, 102400⟩, tR := ⟨631, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 10240⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨4097, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4097, 51200⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨5039, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5039, 51200⟩, tR := ⟨551, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 5120⟩, tR := ⟨5981, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5981, 51200⟩, tR := ⟨1613, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1613, 12800⟩, tR := ⟨6923, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6923, 51200⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨1573, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 10240⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨8807, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8807, 51200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨9749, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9749, 51200⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨10691, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10691, 51200⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨11633, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11633, 51200⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨503, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 2048⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6523, 25600⟩, tR := ⟨13517, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13517, 51200⟩, tR := ⟨5501, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5501, 20480⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3497, 12800⟩, tR := ⟨28447, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨28447, 102400⟩, tR := ⟨14459, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨14459, 51200⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨15401, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨15401, 51200⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨899, 2800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨899, 2800⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨961, 2800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨961, 2800⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨527, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨527, 1400⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨589, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨589, 1400⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨93, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 200⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨713, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨713, 1400⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨217, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨217, 400⟩, tR := ⟨31, 56⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨1581, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1581, 2800⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨1643, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1643, 2800⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨341, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨341, 560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨11103, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11103, 16384⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨11805, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11805, 16384⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨12507, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12507, 16384⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨13209, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13209, 16384⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨28173, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28173, 32768⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨28875, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨28875, 32768⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨29577, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29577, 32768⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨30279, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30279, 32768⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨30981, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30981, 32768⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨31683, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨31683, 32768⟩, tR := ⟨16017, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16017, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S07G1 : SupportHGroupSpec :=
  { hLo := ⟨184477, 200000⟩
    hHi := ⟨384477, 400000⟩
    subcells := [supCol3N10To14S07G1B0, supCol3N10To14S07G1B1, supCol3N10To14S07G1B2] }

def supCol3N10To14S07G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6897, 25000⟩
    sWit := ⟨1699, 2000⟩
    tWit := ⟨1699, 2000⟩
    c := ⟨23, 8⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨631, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 10240⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨521, 3200⟩, tR := ⟨8807, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8807, 51200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨9749, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9749, 51200⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨10691, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10691, 51200⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1513, 6400⟩, tR := ⟨503, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 2048⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨403, 700⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨18172385985, 549755813888⟩)), .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨341, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨341, 560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨81, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨81, 128⟩, tR := ⟨325, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨325, 512⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S07G2 : SupportHGroupSpec :=
  { hLo := ⟨384477, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S07G2B0] }

def supCol3N10To14Strip07 : SupportStripSpec :=
  { rhoLo := ⟨3761, 3200⟩
    rhoHi := ⟨947, 800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨941199041, 1000000000⟩
    bRhoHiHi := ⟨470599521, 500000000⟩
    bRhoLoHi := ⟨471897, 500000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S07G0, supCol3N10To14S07G1, supCol3N10To14S07G2] }

def supCol3N10To14S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨274, 625⟩
    sWit := ⟨4073, 5000⟩
    tWit := ⟨4073, 5000⟩
    c := ⟨117, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨1889, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1889, 10240⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨2071, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2071, 10240⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨2253, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2253, 10240⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨487, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨487, 2048⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨113, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨113, 350⟩, tR := ⟨121, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨121, 350⟩, tR := ⟨129, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨129, 350⟩, tR := ⟨137, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨137, 350⟩, tR := ⟨153, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨153, 350⟩, tR := ⟨169, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨169, 350⟩, tR := ⟨37, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨37, 70⟩, tR := ⟨193, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨193, 350⟩, tR := ⟨201, 350⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨6623282389, 549755813888⟩)), .exact) },
      { tL := ⟨201, 350⟩, tR := ⟨41, 70⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 70⟩, tR := ⟨209, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 350⟩, tR := ⟨213, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 350⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨1683, 2048⟩, tR := ⟨13827, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13827, 16384⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨14553, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14553, 16384⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨15279, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15279, 16384⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S08G0 : SupportHGroupSpec :=
  { hLo := ⟨83879, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S08G0B0] }

def supCol3N10To14Strip08 : SupportStripSpec :=
  { rhoLo := ⟨947, 800⟩
    rhoHi := ⟨763, 640⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨938613961, 1000000000⟩
    bRhoHiHi := ⟨469306981, 500000000⟩
    bRhoLoHi := ⟨470599521, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S08G0] }

def supCol3N10To14S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨5599, 12500⟩
    sWit := ⟨8091, 10000⟩
    tWit := ⟨8091, 10000⟩
    c := ⟨117, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨433, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨433, 10240⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨899, 5120⟩, tR := ⟨99, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨99, 512⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨1263, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨113, 350⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨113, 350⟩, tR := ⟨121, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨121, 350⟩, tR := ⟨137, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨137, 350⟩, tR := ⟨153, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨153, 350⟩, tR := ⟨169, 350⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨169, 350⟩, tR := ⟨37, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨37, 70⟩, tR := ⟨201, 350⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨36912153755, 1099511627776⟩)), .exact) },
      { tL := ⟨201, 350⟩, tR := ⟨41, 70⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 70⟩, tR := ⟨209, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 350⟩, tR := ⟨213, 350⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 350⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨1681, 2048⟩, tR := ⟨13813, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13813, 16384⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨14543, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14543, 16384⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S09G0 : SupportHGroupSpec :=
  { hLo := ⟨83289, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S09G0B0] }

def supCol3N10To14Strip09 : SupportStripSpec :=
  { rhoLo := ⟨763, 640⟩
    rhoHi := ⟨1921, 1600⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨117004841, 125000000⟩
    bRhoHiHi := ⟨936038729, 1000000000⟩
    bRhoLoHi := ⟨469306981, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S09G0] }

def supCol3N10To14S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨46637, 100000⟩
    sWit := ⟨3991, 5000⟩
    tWit := ⟨3991, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨631, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨631, 10240⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨4097, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4097, 51200⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨5039, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5039, 51200⟩, tR := ⟨551, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 5120⟩, tR := ⟨5981, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5981, 51200⟩, tR := ⟨1613, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1613, 12800⟩, tR := ⟨6923, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6923, 51200⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨1573, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 10240⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨8807, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8807, 51200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨9749, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9749, 51200⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨10691, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10691, 51200⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨11633, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11633, 51200⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨503, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 2048⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6523, 25600⟩, tR := ⟨13517, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13517, 51200⟩, tR := ⟨5501, 20480⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5501, 20480⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨527, 1400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨527, 1400⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨1581, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1581, 2800⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨1643, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1643, 2800⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨341, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨341, 560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨13209, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13209, 16384⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨13911, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13911, 16384⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨14613, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14613, 16384⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨15315, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15315, 16384⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨16017, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨16017, 16384⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S10G0 : SupportHGroupSpec :=
  { hLo := ⟨16427, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S10G0B0] }

def supCol3N10To14Strip10 : SupportStripSpec :=
  { rhoLo := ⟨1921, 1600⟩
    rhoHi := ⟨487, 400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨930917679, 1000000000⟩
    bRhoHiHi := ⟨11636471, 12500000⟩
    bRhoLoHi := ⟨936038729, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S10G0] }

def supCol3N10To14S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨48413, 100000⟩
    sWit := ⟨63, 80⟩
    tWit := ⟨63, 80⟩
    c := ⟨57, 20⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨403, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨1643, 2800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1643, 2800⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨341, 560⟩, smooth := some (.line, .exact) },
      { tL := ⟨341, 560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨5699, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5699, 8192⟩, tR := ⟨3027, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3027, 4096⟩, tR := ⟨6409, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6409, 8192⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨7119, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7119, 8192⟩, tR := ⟨3737, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3737, 4096⟩, tR := ⟨7829, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7829, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S11G0 : SupportHGroupSpec :=
  { hLo := ⟨20253, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S11G0B0] }

def supCol3N10To14Strip11 : SupportStripSpec :=
  { rhoLo := ⟨487, 400⟩
    rhoHi := ⟨79, 64⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨925835639, 1000000000⟩
    bRhoHiHi := ⟨23145891, 25000000⟩
    bRhoLoHi := ⟨11636471, 12500000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S11G0] }

def supCol3N10To14S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨401, 800⟩
    sWit := ⟨777, 1000⟩
    tWit := ⟨777, 1000⟩
    c := ⟨113, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨403, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8093, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8093, 12800⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S12G0 : SupportHGroupSpec :=
  { hLo := ⟨999, 1250⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S12G0B0] }

def supCol3N10To14Strip12 : SupportStripSpec :=
  { rhoLo := ⟨79, 64⟩
    rhoHi := ⟨1001, 800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨230198089, 250000000⟩
    bRhoHiHi := ⟨920792357, 1000000000⟩
    bRhoLoHi := ⟨23145891, 25000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S12G0] }

def supCol3N10To14S13G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨26693, 50000⟩
    sWit := ⟨1513, 2000⟩
    tWit := ⟨1513, 2000⟩
    c := ⟨113, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨2213, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2213, 51200⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨10691, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10691, 51200⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨11633, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11633, 51200⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨6523, 25600⟩, tR := ⟨13517, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨13517, 51200⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨93, 280⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨93, 280⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨13855, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13855, 16384⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨14573, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14573, 16384⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S13G0 : SupportHGroupSpec :=
  { hLo := ⟨77821, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S13G0B0] }

def supCol3N10To14Strip13 : SupportStripSpec :=
  { rhoLo := ⟨1001, 800⟩
    rhoHi := ⟨257, 200⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨455410519, 500000000⟩
    bRhoHiHi := ⟨910821039, 1000000000⟩
    bRhoLoHi := ⟨920792357, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S13G0] }

def supCol3N10To14S14G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28229, 50000⟩
    sWit := ⟨7367, 10000⟩
    tWit := ⟨7367, 10000⟩
    c := ⟨14, 5⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S14G0 : SupportHGroupSpec :=
  { hLo := ⟨75829, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S14G0B0] }

def supCol3N10To14Strip14 : SupportStripSpec :=
  { rhoLo := ⟨257, 200⟩
    rhoHi := ⟨211, 160⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨450500841, 500000000⟩
    bRhoHiHi := ⟨901001683, 1000000000⟩
    bRhoLoHi := ⟨910821039, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S14G0] }

def supCol3N10To14S15G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14843, 25000⟩
    sWit := ⟨7173, 10000⟩
    tWit := ⟨7173, 10000⟩
    c := ⟨111, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨93, 175⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨5755, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5755, 8192⟩, tR := ⟨3051, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3051, 4096⟩, tR := ⟨6449, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6449, 8192⟩, tR := ⟨1699, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1699, 2048⟩, tR := ⟨7143, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7143, 8192⟩, tR := ⟨3745, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3745, 4096⟩, tR := ⟨7837, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7837, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S15G0 : SupportHGroupSpec :=
  { hLo := ⟨73937, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S15G0B0] }

def supCol3N10To14Strip15 : SupportStripSpec :=
  { rhoLo := ⟨211, 160⟩
    rhoHi := ⟨541, 400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨445666117, 500000000⟩
    bRhoHiHi := ⟨178266447, 200000000⟩
    bRhoLoHi := ⟨901001683, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S15G0] }

def supCol3N10To14S16G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8101, 12500⟩
    sWit := ⟨6799, 10000⟩
    tWit := ⟨6799, 10000⟩
    c := ⟨109, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1271, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1271, 51200⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨1813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1813, 25600⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨62, 175⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨62, 175⟩, tR := ⟨279, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨279, 700⟩, tR := ⟨31, 70⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31, 70⟩, tR := ⟨341, 700⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨341, 700⟩, tR := ⟨713, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨713, 1400⟩, tR := ⟨93, 175⟩, smooth := some (.line, .exact) },
      { tL := ⟨93, 175⟩, tR := ⟨31, 56⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 56⟩, tR := ⟨403, 700⟩, smooth := some (.line, .exact) },
      { tL := ⟨403, 700⟩, tR := ⟨837, 1400⟩, smooth := some (.line, .exact) },
      { tL := ⟨837, 1400⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨171, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨5839, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5839, 8192⟩, tR := ⟨3087, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3087, 4096⟩, tR := ⟨6509, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6509, 8192⟩, tR := ⟨1711, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1711, 2048⟩, tR := ⟨7179, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7179, 8192⟩, tR := ⟨3757, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3757, 4096⟩, tR := ⟨7849, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7849, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N10To14S16G0 : SupportHGroupSpec :=
  { hLo := ⟨35211, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N10To14S16G0B0] }

def supCol3N10To14Strip16 : SupportStripSpec :=
  { rhoLo := ⟨541, 400⟩
    rhoHi := ⟨71, 50⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨54527177, 62500000⟩
    bRhoHiHi := ⟨872434833, 1000000000⟩
    bRhoLoHi := ⟨178266447, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N10To14S16G0] }

def supCol3N10To14Cover : SupportCoverSpec :=
  { ns := [10, 11, 12, 13, 14]
    rhoStart := ⟨23, 20⟩
    rhoEnd := ⟨71, 50⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N10To14Strip00, supCol3N10To14Strip01, supCol3N10To14Strip02, supCol3N10To14Strip03, supCol3N10To14Strip04, supCol3N10To14Strip05, supCol3N10To14Strip06, supCol3N10To14Strip07, supCol3N10To14Strip08, supCol3N10To14Strip09, supCol3N10To14Strip10, supCol3N10To14Strip11, supCol3N10To14Strip12, supCol3N10To14Strip13, supCol3N10To14Strip14, supCol3N10To14Strip15, supCol3N10To14Strip16] }

end BerryEsseen
