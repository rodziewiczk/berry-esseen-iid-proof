module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Cover `15 ≤ n ≤ 19` on `[23/20, 33/25]` (`R = 3`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supCol3N15To19S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3941, 10000⟩
    sWit := ⟨2099, 2500⟩
    tWit := ⟨2099, 2500⟩
    c := ⟨119, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨3761, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3761, 51200⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨4607, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4607, 51200⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨5453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5453, 51200⟩, tR := ⟨1469, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1469, 12800⟩, tR := ⟨6299, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6299, 51200⟩, tR := ⟨3361, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3361, 25600⟩, tR := ⟨1429, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1429, 10240⟩, tR := ⟨473, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5053, 25600⟩, tR := ⟨10529, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10529, 51200⟩, tR := ⟨1369, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1369, 6400⟩, tR := ⟨455, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨455, 2048⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨54417, 179200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨54417, 179200⟩, tR := ⟨29329, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨29329, 89600⟩, tR := ⟨3357, 8960⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3357, 8960⟩, tR := ⟨37811, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨37811, 89600⟩, tR := ⟨10513, 22400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨10513, 22400⟩, tR := ⟨46293, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨46293, 89600⟩, tR := ⟨25267, 44800⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨3345092057, 137438953472⟩)), .exact) },
      { tL := ⟨25267, 44800⟩, tR := ⟨105309, 179200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨105309, 179200⟩, tR := ⟨214859, 358400⟩, smooth := some (.line, .exact) },
      { tL := ⟨214859, 358400⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N15To19S00G0 : SupportHGroupSpec :=
  { hLo := ⟨21639, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S00G0B0] }

def supCol3N15To19Strip00 : SupportStripSpec :=
  { rhoLo := ⟨23, 20⟩
    rhoHi := ⟨3697, 3200⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨949984657, 1000000000⟩
    bRhoHiHi := ⟨474992329, 500000000⟩
    bRhoLoHi := ⟨190327693, 200000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S00G0] }

def supCol3N15To19S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40079, 100000⟩
    sWit := ⟨8359, 10000⟩
    tWit := ⟨8359, 10000⟩
    c := ⟨119, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨3761, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3761, 51200⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨4607, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4607, 51200⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5053, 25600⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1369, 6400⟩, tR := ⟨5899, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨54417, 179200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨54417, 179200⟩, tR := ⟨29329, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨29329, 89600⟩, tR := ⟨3357, 8960⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3357, 8960⟩, tR := ⟨37811, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨37811, 89600⟩, tR := ⟨10513, 22400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨10513, 22400⟩, tR := ⟨46293, 89600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨46293, 89600⟩, tR := ⟨25267, 44800⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨3526855885, 137438953472⟩)), .exact) },
      { tL := ⟨25267, 44800⟩, tR := ⟨105309, 179200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨105309, 179200⟩, tR := ⟨214859, 358400⟩, smooth := some (.line, .exact) },
      { tL := ⟨214859, 358400⟩, tR := ⟨313, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨313, 512⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨163, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨2807, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2807, 4096⟩, tR := ⟨1495, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1495, 2048⟩, tR := ⟨3173, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3173, 4096⟩, tR := ⟨6529, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6529, 8192⟩, tR := ⟨839, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨839, 1024⟩, tR := ⟨6895, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6895, 8192⟩, tR := ⟨3539, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3539, 4096⟩, tR := ⟨7261, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7261, 8192⟩, tR := ⟨1861, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1861, 2048⟩, tR := ⟨7627, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7627, 8192⟩, tR := ⟨3905, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3905, 4096⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N15To19S01G0 : SupportHGroupSpec :=
  { hLo := ⟨1077, 1250⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S01G0B0] }

def supCol3N15To19Strip01 : SupportStripSpec :=
  { rhoLo := ⟨3697, 3200⟩
    rhoHi := ⟨1857, 1600⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨948334809, 1000000000⟩
    bRhoHiHi := ⟨94833481, 100000000⟩
    bRhoLoHi := ⟨474992329, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S01G0] }

def supCol3N15To19S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨41383, 100000⟩
    sWit := ⟨4143, 5000⟩
    tWit := ⟨4143, 5000⟩
    c := ⟨59, 20⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨3761, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3761, 51200⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨4607, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4607, 51200⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨5453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5453, 51200⟩, tR := ⟨1469, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1469, 12800⟩, tR := ⟨6299, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6299, 51200⟩, tR := ⟨3361, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3361, 25600⟩, tR := ⟨1429, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1429, 10240⟩, tR := ⟨473, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨473, 3200⟩, tR := ⟨7991, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7991, 51200⟩, tR := ⟨4207, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4207, 25600⟩, tR := ⟨8837, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8837, 51200⟩, tR := ⟨463, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨463, 2560⟩, tR := ⟨9683, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9683, 51200⟩, tR := ⟨5053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5053, 25600⟩, tR := ⟨10529, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10529, 51200⟩, tR := ⟨1369, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1369, 6400⟩, tR := ⟨455, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨455, 2048⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨3083, 10240⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨3083, 10240⟩, tR := ⟨8247, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8247, 25600⟩, tR := ⟨4663, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4663, 12800⟩, tR := ⟨2081, 5120⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2081, 5120⟩, tR := ⟨2871, 6400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2871, 6400⟩, tR := ⟨12563, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12563, 25600⟩, tR := ⟨6821, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6821, 12800⟩, tR := ⟨14721, 25600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨655666955, 34359738368⟩)), .exact) },
      { tL := ⟨14721, 25600⟩, tR := ⟨30521, 51200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨30521, 51200⟩, tR := ⟨62121, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62121, 102400⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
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

def supCol3N15To19S02G0 : SupportHGroupSpec :=
  { hLo := ⟨42689, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S02G0B0] }

def supCol3N15To19Strip02 : SupportStripSpec :=
  { rhoLo := ⟨1857, 1600⟩
    rhoHi := ⟨937, 800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨945046957, 1000000000⟩
    bRhoHiHi := ⟨472523479, 500000000⟩
    bRhoLoHi := ⟨94833481, 100000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S02G0] }

def supCol3N15To19S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨42647, 100000⟩
    sWit := ⟨1643, 2000⟩
    tWit := ⟨1643, 2000⟩
    c := ⟨59, 20⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5053, 25600⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1369, 6400⟩, tR := ⟨5899, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨3083, 10240⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨3083, 10240⟩, tR := ⟨8247, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨8247, 25600⟩, tR := ⟨4663, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨4663, 12800⟩, tR := ⟨2081, 5120⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2081, 5120⟩, tR := ⟨2871, 6400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨2871, 6400⟩, tR := ⟨12563, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨12563, 25600⟩, tR := ⟨6821, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6821, 12800⟩, tR := ⟨14721, 25600⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨23689429673, 1099511627776⟩)), .exact) },
      { tL := ⟨14721, 25600⟩, tR := ⟨30521, 51200⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨30521, 51200⟩, tR := ⟨62121, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62121, 102400⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨159, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨159, 256⟩, tR := ⟨163, 256⟩, smooth := some (.line, .upper) },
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
      { tL := ⟨7817, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N15To19S03G0 : SupportHGroupSpec :=
  { hLo := ⟨84611, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S03G0B0] }

def supCol3N15To19Strip03 : SupportStripSpec :=
  { rhoLo := ⟨937, 800⟩
    rhoHi := ⟨1891, 1600⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨941774843, 1000000000⟩
    bRhoHiHi := ⟨235443711, 250000000⟩
    bRhoLoHi := ⟨472523479, 500000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S03G0] }

def supCol3N15To19S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨351, 800⟩
    sWit := ⟨509, 625⟩
    tWit := ⟨509, 625⟩
    c := ⟨117, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5053, 25600⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1369, 6400⟩, tR := ⟨5899, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨129, 400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨129, 400⟩, tR := ⟨73, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨73, 200⟩, tR := ⟨163, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 400⟩, tR := ⟨9, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 20⟩, tR := ⟨197, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨197, 400⟩, tR := ⟨107, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨107, 200⟩, tR := ⟨231, 400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨14177351805, 549755813888⟩)), .exact) },
      { tL := ⟨231, 400⟩, tR := ⟨479, 800⟩, smooth := some ((.coord .cos .cosAdd .left), .exact) },
      { tL := ⟨479, 800⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N15To19S04G0 : SupportHGroupSpec :=
  { hLo := ⟨83857, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S04G0B0] }

def supCol3N15To19Strip04 : SupportStripSpec :=
  { rhoLo := ⟨1891, 1600⟩
    rhoHi := ⟨477, 400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨469259203, 500000000⟩
    bRhoHiHi := ⟨938518407, 1000000000⟩
    bRhoLoHi := ⟨235443711, 250000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S04G0] }

def supCol3N15To19S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨23117, 50000⟩
    sWit := ⟨4003, 5000⟩
    tWit := ⟨4003, 5000⟩
    c := ⟨57, 20⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨3761, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3761, 51200⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨4607, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4607, 51200⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨5453, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5453, 51200⟩, tR := ⟨1469, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1469, 12800⟩, tR := ⟨6299, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6299, 51200⟩, tR := ⟨3361, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3361, 25600⟩, tR := ⟨1429, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1429, 10240⟩, tR := ⟨473, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨473, 3200⟩, tR := ⟨7991, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7991, 51200⟩, tR := ⟨4207, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4207, 25600⟩, tR := ⟨8837, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8837, 51200⟩, tR := ⟨463, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨463, 2560⟩, tR := ⟨9683, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9683, 51200⟩, tR := ⟨5053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5053, 25600⟩, tR := ⟨10529, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10529, 51200⟩, tR := ⟨1369, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1369, 6400⟩, tR := ⟨455, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨455, 2048⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨12221, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12221, 51200⟩, tR := ⟨3161, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨241, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨241, 800⟩, tR := ⟨129, 400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨129, 400⟩, tR := ⟨11, 32⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨11, 32⟩, tR := ⟨73, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨73, 200⟩, tR := ⟨163, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 400⟩, tR := ⟨9, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 20⟩, tR := ⟨197, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨197, 400⟩, tR := ⟨107, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨107, 200⟩, tR := ⟨231, 400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨5769199191, 137438953472⟩)), .exact) },
      { tL := ⟨231, 400⟩, tR := ⟨479, 800⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨20171326453, 1099511627776⟩)), .exact) },
      { tL := ⟨479, 800⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N15To19S05G0 : SupportHGroupSpec :=
  { hLo := ⟨82389, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S05G0B0] }

def supCol3N15To19Strip05 : SupportStripSpec :=
  { rhoLo := ⟨477, 400⟩
    rhoHi := ⟨971, 800⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨93205231, 100000000⟩
    bRhoHiHi := ⟨932052311, 1000000000⟩
    bRhoLoHi := ⟨938518407, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S05G0] }

def supCol3N15To19S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨48477, 100000⟩
    sWit := ⟨7871, 10000⟩
    tWit := ⟨7871, 10000⟩
    c := ⟨57, 20⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5053, 25600⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1369, 6400⟩, tR := ⟨5899, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨241, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨241, 800⟩, tR := ⟨129, 400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨129, 400⟩, tR := ⟨73, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨73, 200⟩, tR := ⟨163, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 400⟩, tR := ⟨9, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 20⟩, tR := ⟨197, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨197, 400⟩, tR := ⟨107, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨107, 200⟩, tR := ⟨231, 400⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨53542027703, 1099511627776⟩)), .exact) },
      { tL := ⟨231, 400⟩, tR := ⟨479, 800⟩, smooth := some ((.coord .cos .cosAdd (.const ⟨20171326453, 1099511627776⟩)), .exact) },
      { tL := ⟨479, 800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨7119, 8192⟩, tR := ⟨14593, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14593, 16384⟩, tR := ⟨3737, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3737, 4096⟩, tR := ⟨7829, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7829, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N15To19S06G0 : SupportHGroupSpec :=
  { hLo := ⟨80971, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S06G0B0] }

def supCol3N15To19Strip06 : SupportStripSpec :=
  { rhoLo := ⟨971, 800⟩
    rhoHi := ⟨247, 200⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨462824081, 500000000⟩
    bRhoHiHi := ⟨925648163, 1000000000⟩
    bRhoLoHi := ⟨932052311, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S06G0] }

def supCol3N15To19S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨52679, 100000⟩
    sWit := ⟨761, 1000⟩
    tWit := ⟨761, 1000⟩
    c := ⟨113, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨2069, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2069, 51200⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨583, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 10240⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨3761, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3761, 51200⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨4607, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4607, 51200⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨7991, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7991, 51200⟩, tR := ⟨4207, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4207, 25600⟩, tR := ⟨8837, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8837, 51200⟩, tR := ⟨463, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨463, 2560⟩, tR := ⟨9683, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9683, 51200⟩, tR := ⟨5053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5053, 25600⟩, tR := ⟨10529, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10529, 51200⟩, tR := ⟨1369, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1369, 6400⟩, tR := ⟨455, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨455, 2048⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨12221, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12221, 51200⟩, tR := ⟨3161, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨241, 800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨241, 800⟩, tR := ⟨129, 400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨129, 400⟩, tR := ⟨73, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨73, 200⟩, tR := ⟨163, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 400⟩, tR := ⟨9, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 20⟩, tR := ⟨197, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨197, 400⟩, tR := ⟨107, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨107, 200⟩, tR := ⟨89, 160⟩, smooth := some (.line, .exact) },
      { tL := ⟨89, 160⟩, tR := ⟨231, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨231, 400⟩, tR := ⟨479, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨479, 800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8093, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8093, 12800⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨13137, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13137, 16384⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨13855, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13855, 16384⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨14573, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14573, 16384⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨15291, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15291, 16384⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supCol3N15To19S07G0 : SupportHGroupSpec :=
  { hLo := ⟨78277, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S07G0B0] }

def supCol3N15To19Strip07 : SupportStripSpec :=
  { rhoLo := ⟨247, 200⟩
    rhoHi := ⟨511, 400⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨456511841, 500000000⟩
    bRhoHiHi := ⟨913023683, 1000000000⟩
    bRhoLoHi := ⟨925648163, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S07G0] }

def supCol3N15To19S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨56569, 100000⟩
    sWit := ⟨7359, 10000⟩
    tWit := ⟨7359, 10000⟩
    c := ⟨14, 5⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1223, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1223, 51200⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨463, 2560⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨1369, 6400⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨129, 400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨129, 400⟩, tR := ⟨73, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨73, 200⟩, tR := ⟨163, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨163, 400⟩, tR := ⟨9, 20⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9, 20⟩, tR := ⟨197, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨197, 400⟩, tR := ⟨107, 200⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨107, 200⟩, tR := ⟨231, 400⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨231, 400⟩, tR := ⟨479, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨479, 800⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supCol3N15To19S08G0 : SupportHGroupSpec :=
  { hLo := ⟨75757, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supCol3N15To19S08G0B0] }

def supCol3N15To19Strip08 : SupportStripSpec :=
  { rhoLo := ⟨511, 400⟩
    rhoHi := ⟨33, 25⟩
    R := ⟨3, 1⟩
    bRhoHiLo := ⟨900640893, 1000000000⟩
    bRhoHiHi := ⟨450320447, 500000000⟩
    bRhoLoHi := ⟨913023683, 1000000000⟩
    sRhoLo := ⟨3, 1⟩
    hGroups := [supCol3N15To19S08G0] }

def supCol3N15To19Cover : SupportCoverSpec :=
  { ns := [15, 16, 17, 18, 19]
    rhoStart := ⟨23, 20⟩
    rhoEnd := ⟨33, 25⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supCol3N15To19Strip00, supCol3N15To19Strip01, supCol3N15To19Strip02, supCol3N15To19Strip03, supCol3N15To19Strip04, supCol3N15To19Strip05, supCol3N15To19Strip06, supCol3N15To19Strip07, supCol3N15To19Strip08] }

end BerryEsseen
