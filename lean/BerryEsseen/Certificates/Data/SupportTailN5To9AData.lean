module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `5 ≤ n ≤ 9` on `[7361/4000, 3]` — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN5To9AS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨85369, 100000⟩
    sWit := ⟨6181, 10000⟩
    tWit := ⟨6181, 10000⟩
    c := ⟨89, 40⟩
    tau := ⟨21, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1047, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨101105633, 274877906944⟩)) },
      { tL := ⟨1047, 25600⟩, tR := ⟨847, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨847, 12800⟩, tR := ⟨747, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨747, 6400⟩, tR := ⟨2141, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2141, 12800⟩, tR := ⟨697, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨21, 50⟩, tR := ⟨14577, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨14577, 32000⟩, tR := ⟨7857, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7857, 16000⟩, tR := ⟨16851, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16851, 32000⟩, tR := ⟨4497, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4497, 8000⟩, tR := ⟨153, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨153, 256⟩, tR := ⟨307, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨307, 512⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨169, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.line, .upper) },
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

def supTailN5To9AS00G0 : SupportHGroupSpec :=
  { hLo := ⟨52079, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS00G0B0] }

def supTailN5To9AStrip00 : SupportStripSpec :=
  { rhoLo := ⟨7361, 4000⟩
    rhoHi := ⟨15361, 8000⟩
    R := ⟨41, 10⟩
    bRhoHiLo := ⟨749241453, 1000000000⟩
    bRhoHiHi := ⟨374620727, 500000000⟩
    bRhoLoHi := ⟨95883863, 125000000⟩
    sRhoLo := ⟨3374391, 1000000⟩
    hGroups := [supTailN5To9AS00G0] }

def supTailN5To9AS01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨86603, 100000⟩
    sWit := ⟨743, 1250⟩
    tWit := ⟨743, 1250⟩
    c := ⟨11, 5⟩
    tau := ⟨21, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1047, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨469139347, 1099511627776⟩)) },
      { tL := ⟨1047, 25600⟩, tR := ⟨847, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨847, 12800⟩, tR := ⟨747, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨747, 6400⟩, tR := ⟨2141, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2141, 12800⟩, tR := ⟨697, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨21, 50⟩, tR := ⟨14627, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨14627, 32000⟩, tR := ⟨7907, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7907, 16000⟩, tR := ⟨17001, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17001, 32000⟩, tR := ⟨4547, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4547, 8000⟩, tR := ⟨155, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨155, 256⟩, tR := ⟨311, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨311, 512⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨789, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 1024⟩, tR := ⟨207, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨207, 256⟩, tR := ⟨867, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨867, 1024⟩, tR := ⟨453, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨453, 512⟩, tR := ⟨945, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨945, 1024⟩, tR := ⟨123, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨123, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9AS01G0 : SupportHGroupSpec :=
  { hLo := ⟨1, 2⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS01G0B0] }

def supTailN5To9AStrip01 : SupportStripSpec :=
  { rhoLo := ⟨15361, 8000⟩
    rhoHi := ⟨2, 1⟩
    R := ⟨41, 10⟩
    bRhoHiLo := ⟨732050807, 1000000000⟩
    bRhoHiHi := ⟨91506351, 125000000⟩
    bRhoLoHi := ⟨374620727, 500000000⟩
    sRhoLo := ⟨3418607, 1000000⟩
    hGroups := [supTailN5To9AS01G0] }

def supTailN5To9AS02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22059, 25000⟩
    sWit := ⟨3013, 5000⟩
    tWit := ⟨3013, 5000⟩
    c := ⟨41, 20⟩
    tau := ⟨21, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1047, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨74429905, 137438953472⟩)) },
      { tL := ⟨1047, 25600⟩, tR := ⟨847, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨847, 12800⟩, tR := ⟨2341, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2341, 25600⟩, tR := ⟨747, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨747, 6400⟩, tR := ⟨727, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨727, 5120⟩, tR := ⟨2141, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2141, 12800⟩, tR := ⟨697, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨21, 50⟩, tR := ⟨29079, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨29079, 64000⟩, tR := ⟨15639, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15639, 32000⟩, tR := ⟨33477, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨33477, 64000⟩, tR := ⟨8919, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8919, 16000⟩, tR := ⟨303, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨303, 512⟩, tR := ⟨19, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 32⟩, tR := ⟨305, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨305, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨6527, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6527, 9216⟩, tR := ⟨3431, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3431, 4608⟩, tR := ⟨2399, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2399, 3072⟩, tR := ⟨1883, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1883, 2304⟩, tR := ⟨7867, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7867, 9216⟩, tR := ⟨1367, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1367, 1536⟩, tR := ⟨8537, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8537, 9216⟩, tR := ⟨1109, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1109, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9AS02G0 : SupportHGroupSpec :=
  { hLo := ⟨23529, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS02G0B0] }

def supTailN5To9AStrip02 : SupportStripSpec :=
  { rhoLo := ⟨2, 1⟩
    rhoHi := ⟨17, 8⟩
    R := ⟨9, 2⟩
    bRhoHiLo := ⟨353185731, 500000000⟩
    bRhoHiHi := ⟨706371463, 1000000000⟩
    bRhoLoHi := ⟨91506351, 125000000⟩
    sRhoLo := ⟨3464101, 1000000⟩
    hGroups := [supTailN5To9AS02G0] }

def supTailN5To9AS03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨89581, 100000⟩
    sWit := ⟨5699, 10000⟩
    tWit := ⟨5699, 10000⟩
    c := ⟨41, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨783, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨912746413, 549755813888⟩)) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨27031, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨27031, 64000⟩, tR := ⟨14871, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨14871, 32000⟩, tR := ⟨32453, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32453, 64000⟩, tR := ⟨8791, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8791, 16000⟩, tR := ⟨303, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨303, 512⟩, tR := ⟨19, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 32⟩, tR := ⟨305, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨305, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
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

def supTailN5To9AS03G0 : SupportHGroupSpec :=
  { hLo := ⟨11111, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS03G0B0] }

def supTailN5To9AStrip03 : SupportStripSpec :=
  { rhoLo := ⟨17, 8⟩
    rhoHi := ⟨9, 4⟩
    R := ⟨9, 2⟩
    bRhoHiLo := ⟨170526009, 250000000⟩
    bRhoHiHi := ⟨682104037, 1000000000⟩
    bRhoLoHi := ⟨706371463, 1000000000⟩
    sRhoLo := ⟨1768871, 500000⟩
    hGroups := [supTailN5To9AS03G0] }

def supTailN5To9AS04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22913, 25000⟩
    sWit := ⟨5507, 10000⟩
    tWit := ⟨5507, 10000⟩
    c := ⟨15, 8⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1383, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1383, 51200⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨663, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨4481, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4481, 25600⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨5647, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5647, 25600⟩, tR := ⟨623, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 2560⟩, tR := ⟨6813, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7979, 25600⟩, tR := ⟨16541, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨16541, 51200⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨19, 50⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨133, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨133, 320⟩, tR := ⟨361, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨361, 800⟩, tR := ⟨779, 1600⟩, smooth := some (.line, .exact) },
      { tL := ⟨779, 1600⟩, tR := ⟨209, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 400⟩, tR := ⟨893, 1600⟩, smooth := some (.line, .exact) },
      { tL := ⟨893, 1600⟩, tR := ⟨19, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 32⟩, tR := ⟨305, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨305, 512⟩, tR := ⟨153, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨153, 256⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨711, 1024⟩, tR := ⟨375, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨375, 512⟩, tR := ⟨789, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨789, 1024⟩, tR := ⟨207, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨207, 256⟩, tR := ⟨867, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨867, 1024⟩, tR := ⟨453, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨453, 512⟩, tR := ⟨945, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨945, 1024⟩, tR := ⟨123, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨123, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9AS04G0 : SupportHGroupSpec :=
  { hLo := ⟨2, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS04G0B0] }

def supTailN5To9AStrip04 : SupportStripSpec :=
  { rhoLo := ⟨9, 4⟩
    rhoHi := ⟨5, 2⟩
    R := ⟨49, 10⟩
    bRhoHiLo := ⟨39841163, 62500000⟩
    bRhoHiHi := ⟨637458609, 1000000000⟩
    bRhoLoHi := ⟨682104037, 1000000000⟩
    sRhoLo := ⟨56472, 15625⟩
    hGroups := [supTailN5To9AS04G0] }

def supTailN5To9AS05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18631, 20000⟩
    sWit := ⟨5711, 10000⟩
    tWit := ⟨5711, 10000⟩
    c := ⟨17, 10⟩
    tau := ⟨2, 5⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨203, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨203, 5120⟩, tR := ⟨163, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨163, 2560⟩, tR := ⟨449, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨449, 5120⟩, tR := ⟨143, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨143, 1280⟩, tR := ⟨409, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨409, 2560⟩, tR := ⟨133, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨133, 640⟩, tR := ⟨131, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨131, 512⟩, tR := ⟨389, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨389, 1280⟩, tR := ⟨901, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨901, 2560⟩, tR := ⟨2, 5⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨2, 5⟩, tR := ⟨141, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨141, 320⟩, tR := ⟨77, 160⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 160⟩, tR := ⟨167, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨167, 320⟩, tR := ⟨9, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨9, 16⟩, tR := ⟨289, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨289, 512⟩, tR := ⟨145, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨145, 256⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨339, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨6479, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6479, 9216⟩, tR := ⟨1705, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1705, 2304⟩, tR := ⟨2387, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2387, 3072⟩, tR := ⟨3751, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3751, 4608⟩, tR := ⟨7843, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7843, 9216⟩, tR := ⟨341, 384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨341, 384⟩, tR := ⟨8525, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8525, 9216⟩, tR := ⟨4433, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4433, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9AS05G0 : SupportHGroupSpec :=
  { hLo := ⟨36363, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS05G0B0] }

def supTailN5To9AStrip05 : SupportStripSpec :=
  { rhoLo := ⟨5, 2⟩
    rhoHi := ⟨11, 4⟩
    R := ⟨57, 10⟩
    bRhoHiLo := ⟨597466729, 1000000000⟩
    bRhoHiHi := ⟨59746673, 100000000⟩
    bRhoLoHi := ⟨637458609, 1000000000⟩
    sRhoLo := ⟨3774917, 1000000⟩
    hGroups := [supTailN5To9AS05G0] }

def supTailN5To9AS06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨47141, 50000⟩
    sWit := ⟨5221, 10000⟩
    tWit := ⟨5221, 10000⟩
    c := ⟨8, 5⟩
    tau := ⟨41, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨831, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨4487118429, 1099511627776⟩)) },
      { tL := ⟨831, 12800⟩, tR := ⟨731, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨731, 6400⟩, tR := ⟨2093, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2093, 12800⟩, tR := ⟨681, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨681, 3200⟩, tR := ⟨671, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 2560⟩, tR := ⟨1993, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1993, 6400⟩, tR := ⟨4617, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4617, 12800⟩, tR := ⟨41, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨41, 100⟩, tR := ⟨14321, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨14321, 32000⟩, tR := ⟨7761, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7761, 16000⟩, tR := ⟨16723, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16723, 32000⟩, tR := ⟨4481, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4481, 8000⟩, tR := ⟨153, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨153, 256⟩, tR := ⟨307, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨307, 512⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨6527, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6527, 9216⟩, tR := ⟨3431, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3431, 4608⟩, tR := ⟨2399, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2399, 3072⟩, tR := ⟨1883, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1883, 2304⟩, tR := ⟨7867, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7867, 9216⟩, tR := ⟨1367, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1367, 1536⟩, tR := ⟨8537, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8537, 9216⟩, tR := ⟨1109, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1109, 1152⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9AS06G0 : SupportHGroupSpec :=
  { hLo := ⟨33333, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9AS06G0B0] }

def supTailN5To9AStrip06 : SupportStripSpec :=
  { rhoLo := ⟨11, 4⟩
    rhoHi := ⟨3, 1⟩
    R := ⟨57, 10⟩
    bRhoHiLo := ⟨140388203, 250000000⟩
    bRhoHiHi := ⟨561552813, 1000000000⟩
    bRhoLoHi := ⟨59746673, 100000000⟩
    sRhoLo := ⟨3944933, 1000000⟩
    hGroups := [supTailN5To9AS06G0] }

def supTailN5To9ACover : SupportCoverSpec :=
  { ns := [5, 6, 7, 8, 9]
    rhoStart := ⟨7361, 4000⟩
    rhoEnd := ⟨3, 1⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN5To9AStrip00, supTailN5To9AStrip01, supTailN5To9AStrip02, supTailN5To9AStrip03, supTailN5To9AStrip04, supTailN5To9AStrip05, supTailN5To9AStrip06] }

end BerryEsseen
