module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN25To31S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9151, 12500⟩
    sWit := ⟨5327, 5000⟩
    tWit := ⟨5327, 5000⟩
    c := ⟨89, 40⟩
    tau := ⟨1, 4⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨31, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨31, 1024⟩, tR := ⟨23, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨23, 512⟩, tR := ⟨19, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨19, 256⟩, tR := ⟨53, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨53, 512⟩, tR := ⟨17, 128⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨17, 128⟩, tR := ⟨83, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨83, 512⟩, tR := ⟨49, 256⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨49, 256⟩, tR := ⟨113, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨113, 512⟩, tR := ⟨1, 4⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨1, 4⟩, tR := ⟨445, 1536⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨445, 1536⟩, tR := ⟨253, 768⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨253, 768⟩, tR := ⟨189, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨189, 512⟩, tR := ⟨95, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨6759, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6759, 16000⟩, tR := ⟨30197, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30197, 64000⟩, tR := ⟨16679, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16679, 32000⟩, tR := ⟨36519, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36519, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN25To31S00G0 : SupportHGroupSpec :=
  { hLo := ⟨9653, 20000⟩
    hHi := ⟨29653, 40000⟩
    subcells := [supTailN25To31S00G0B0] }

def supTailN25To31S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨13423, 20000⟩
    sWit := ⟨3823, 5000⟩
    tWit := ⟨3823, 5000⟩
    c := ⟨81, 40⟩
    tau := ⟨27, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2007, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2007, 102400⟩, tR := ⟨1207, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1207, 51200⟩, tR := ⟨2821, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2821, 102400⟩, tR := ⟨807, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨807, 25600⟩, tR := ⟨2021, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2021, 51200⟩, tR := ⟨607, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 12800⟩, tR := ⟨567, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 10240⟩, tR := ⟨1621, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1621, 25600⟩, tR := ⟨3649, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3649, 51200⟩, tR := ⟨507, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨507, 6400⟩, tR := ⟨4463, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4463, 51200⟩, tR := ⟨487, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨487, 5120⟩, tR := ⟨5277, 51200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨5277, 51200⟩, tR := ⟨1421, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1421, 12800⟩, tR := ⟨6091, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6091, 51200⟩, tR := ⟨3249, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3249, 25600⟩, tR := ⟨1381, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1381, 10240⟩, tR := ⟨457, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨457, 3200⟩, tR := ⟨7719, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7719, 51200⟩, tR := ⟨4063, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4063, 25600⟩, tR := ⟨8533, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8533, 51200⟩, tR := ⟨447, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨447, 2560⟩, tR := ⟨9347, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9347, 51200⟩, tR := ⟨4877, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4877, 25600⟩, tR := ⟨10161, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10161, 51200⟩, tR := ⟨1321, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1321, 6400⟩, tR := ⟨439, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨439, 2048⟩, tR := ⟨5691, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5691, 25600⟩, tR := ⟨11789, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11789, 51200⟩, tR := ⟨3049, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3049, 12800⟩, tR := ⟨12603, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨12603, 51200⟩, tR := ⟨1301, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1301, 5120⟩, tR := ⟨13417, 51200⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨13417, 51200⟩, tR := ⟨27, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨27, 100⟩, tR := ⟨14397, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨14397, 51200⟩, tR := ⟨1497, 5120⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1497, 5120⟩, tR := ⟨15543, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨15543, 51200⟩, tR := ⟨4029, 12800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4029, 12800⟩, tR := ⟨16689, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨16689, 51200⟩, tR := ⟨8631, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8631, 25600⟩, tR := ⟨2301, 6400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2301, 6400⟩, tR := ⟨9777, 25600⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨9777, 25600⟩, tR := ⟨207, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨54961, 128000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨54961, 128000⟩, tR := ⟨7209, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨60383, 128000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨60383, 128000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨13161, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13161, 25600⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨71227, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨71227, 128000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨76649, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨76649, 128000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨11649, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11649, 16384⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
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

def supTailN25To31S00G1 : SupportHGroupSpec :=
  { hLo := ⟨29653, 40000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S00G1B0] }

def supTailN25To31Strip00 : SupportStripSpec :=
  { rhoLo := ⟨19, 10⟩
    rhoHi := ⟨663, 320⟩
    R := ⟨1063, 160⟩
    bRhoHiLo := ⟨717107423, 1000000000⟩
    bRhoHiHi := ⟨22409607, 31250000⟩
    bRhoLoHi := ⟨94209063, 125000000⟩
    sRhoLo := ⟨681469, 200000⟩
    hGroups := [supTailN25To31S00G0, supTailN25To31S00G1] }

def supTailN25To31S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1119, 1250⟩
    sWit := ⟨1843, 2500⟩
    tWit := ⟨1843, 2500⟩
    c := ⟨77, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨463, 2560⟩, tR := ⟨5053, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨5053, 25600⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1369, 6400⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨3161, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3161, 12800⟩, tR := ⟨1349, 5120⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨4619, 15360⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4619, 15360⟩, tR := ⟨12343, 38400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨12343, 38400⟩, tR := ⟨6967, 19200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨6967, 19200⟩, tR := ⟨207, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S01G0 : SupportHGroupSpec :=
  { hLo := ⟨5571, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S01G0B0] }

def supTailN25To31Strip01 : SupportStripSpec :=
  { rhoLo := ⟨663, 320⟩
    rhoHi := ⟨359, 160⟩
    R := ⟨559, 80⟩
    bRhoHiLo := ⟨341642623, 500000000⟩
    bRhoHiHi := ⟨683285247, 1000000000⟩
    bRhoLoHi := ⟨22409607, 31250000⟩
    sRhoLo := ⟨3506089, 1000000⟩
    hGroups := [supTailN25To31S01G0] }

def supTailN25To31S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9103, 10000⟩
    sWit := ⟨7243, 10000⟩
    tWit := ⟨7243, 10000⟩
    c := ⟨73, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨1669, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨473, 3200⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨463, 2560⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1369, 6400⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨1543, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨1543, 5120⟩, tR := ⟨4131, 12800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4131, 12800⟩, tR := ⟨2339, 6400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2339, 6400⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨7259, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7259, 16000⟩, tR := ⟨31697, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31697, 64000⟩, tR := ⟨17179, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17179, 32000⟩, tR := ⟨37019, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37019, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S02G0 : SupportHGroupSpec :=
  { hLo := ⟨41397, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S02G0B0] }

def supTailN25To31Strip02 : SupportStripSpec :=
  { rhoLo := ⟨359, 160⟩
    rhoHi := ⟨773, 320⟩
    R := ⟨1173, 160⟩
    bRhoHiLo := ⟨3259877, 5000000⟩
    bRhoHiHi := ⟨651975401, 1000000000⟩
    bRhoLoHi := ⟨683285247, 1000000000⟩
    sRhoLo := ⟨45129, 12500⟩
    hGroups := [supTailN25To31S02G0] }

def supTailN25To31S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨92231, 100000⟩
    sWit := ⟨7129, 10000⟩
    tWit := ⟨7129, 10000⟩
    c := ⟨69, 40⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨839, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨839, 25600⟩, tR := ⟨639, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨639, 12800⟩, tR := ⟨1717, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 25600⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨519, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨519, 5120⟩, tR := ⟨1517, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1517, 12800⟩, tR := ⟨489, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨489, 3200⟩, tR := ⟨479, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨479, 2560⟩, tR := ⟨1417, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1417, 6400⟩, tR := ⟨3273, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨4233, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4233, 12800⟩, tR := ⟨2377, 6400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2377, 6400⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨7309, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7309, 16000⟩, tR := ⟨31847, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31847, 64000⟩, tR := ⟨17229, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17229, 32000⟩, tR := ⟨37069, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37069, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S03G0 : SupportHGroupSpec :=
  { hLo := ⟨38647, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S03G0B0] }

def supTailN25To31Strip03 : SupportStripSpec :=
  { rhoLo := ⟨773, 320⟩
    rhoHi := ⟨207, 80⟩
    R := ⟨307, 40⟩
    bRhoHiLo := ⟨38935193, 62500000⟩
    bRhoHiHi := ⟨622963089, 1000000000⟩
    bRhoLoHi := ⟨651975401, 1000000000⟩
    sRhoLo := ⟨148783, 40000⟩
    hGroups := [supTailN25To31S03G0] }

def supTailN25To31S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨94001, 100000⟩
    sWit := ⟨1337, 1250⟩
    tWit := ⟨1337, 1250⟩
    c := ⟨69, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨623, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 12800⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1469, 12800⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨473, 3200⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨463, 2560⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1369, 6400⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨8409, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨8409, 25600⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨195, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨195, 512⟩, tR := ⟨6859, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨6859, 16000⟩, tR := ⟨30497, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30497, 64000⟩, tR := ⟨16779, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16779, 32000⟩, tR := ⟨36619, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36619, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨5657, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5657, 8192⟩, tR := ⟨3009, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3009, 4096⟩, tR := ⟨6379, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6379, 8192⟩, tR := ⟨1685, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1685, 2048⟩, tR := ⟨7101, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7101, 8192⟩, tR := ⟨3731, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3731, 4096⟩, tR := ⟨7823, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7823, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S04G0 : SupportHGroupSpec :=
  { hLo := ⟨6823, 20000⟩
    hHi := ⟨26823, 40000⟩
    subcells := [supTailN25To31S04G0B0] }

def supTailN25To31S04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨14837, 20000⟩
    sWit := ⟨1709, 2000⟩
    tWit := ⟨1709, 2000⟩
    c := ⟨67, 40⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨839, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨839, 25600⟩, tR := ⟨639, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨639, 12800⟩, tR := ⟨1717, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 25600⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨519, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨519, 5120⟩, tR := ⟨1517, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1517, 12800⟩, tR := ⟨3473, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3473, 25600⟩, tR := ⟨489, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨489, 3200⟩, tR := ⟨479, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨479, 2560⟩, tR := ⟨1417, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1417, 6400⟩, tR := ⟨6107, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6107, 25600⟩, tR := ⟨3273, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨16111, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨16111, 51200⟩, tR := ⟨8687, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨8687, 25600⟩, tR := ⟨199, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨7009, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7009, 16000⟩, tR := ⟨30947, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30947, 64000⟩, tR := ⟨16929, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16929, 32000⟩, tR := ⟨36769, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36769, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN25To31S04G1 : SupportHGroupSpec :=
  { hLo := ⟨26823, 40000⟩
    hHi := ⟨66823, 80000⟩
    subcells := [supTailN25To31S04G1B0] }

def supTailN25To31S04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨27491, 50000⟩
    sWit := ⟨977, 1250⟩
    tWit := ⟨977, 1250⟩
    c := ⟨33, 20⟩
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
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨899, 5120⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨293, 1280⟩, tR := ⟨677, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨889, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨889, 2560⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨1771, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S04G2 : SupportHGroupSpec :=
  { hLo := ⟨66823, 80000⟩
    hHi := ⟨146823, 160000⟩
    subcells := [supTailN25To31S04G2B0] }

def supTailN25To31S04G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨39741, 100000⟩
    sWit := ⟨7183, 10000⟩
    tWit := ⟨7183, 10000⟩
    c := ⟨33, 20⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨251, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨251, 10240⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨353, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨353, 5120⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨899, 5120⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨1081, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1081, 5120⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1657, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨1657, 5120⟩, tR := ⟨889, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨889, 2560⟩, tR := ⟨1899, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨1899, 5120⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨1771, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S04G3 : SupportHGroupSpec :=
  { hLo := ⟨146823, 160000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S04G3B0] }

def supTailN25To31Strip04 : SupportStripSpec :=
  { rhoLo := ⟨207, 80⟩
    rhoHi := ⟨469, 160⟩
    R := ⟨669, 80⟩
    bRhoHiLo := ⟨142763211, 250000000⟩
    bRhoHiHi := ⟨114210569, 200000000⟩
    bRhoLoHi := ⟨622963089, 1000000000⟩
    sRhoLo := ⟨1916713, 500000⟩
    hGroups := [supTailN25To31S04G0, supTailN25To31S04G1, supTailN25To31S04G2, supTailN25To31S04G3] }

def supTailN25To31S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3809, 4000⟩
    sWit := ⟨10729, 10000⟩
    tWit := ⟨10729, 10000⟩
    c := ⟨63, 40⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨639, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨639, 12800⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨1517, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1517, 12800⟩, tR := ⟨489, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨489, 3200⟩, tR := ⟨479, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨479, 2560⟩, tR := ⟨1417, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1417, 6400⟩, tR := ⟨3273, 12800⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨2153, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2153, 6400⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨3467, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3467, 8000⟩, tR := ⟨15361, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15361, 32000⟩, tR := ⟨8427, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8427, 16000⟩, tR := ⟨18347, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18347, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S05G0 : SupportHGroupSpec :=
  { hLo := ⟨15267, 50000⟩
    hHi := ⟨65267, 100000⟩
    subcells := [supTailN25To31S05G0B0] }

def supTailN25To31S05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨15153, 20000⟩
    sWit := ⟨4211, 5000⟩
    tWit := ⟨4211, 5000⟩
    c := ⟨61, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨293, 1280⟩, tR := ⟨677, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨889, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨889, 2560⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨1771, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨5671, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5671, 8192⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3015, 4096⟩, tR := ⟨6389, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6389, 8192⟩, tR := ⟨1687, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1687, 2048⟩, tR := ⟨7107, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7107, 8192⟩, tR := ⟨3733, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3733, 4096⟩, tR := ⟨7825, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7825, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S05G1 : SupportHGroupSpec :=
  { hLo := ⟨65267, 100000⟩
    hHi := ⟨165267, 200000⟩
    subcells := [supTailN25To31S05G1B0] }

def supTailN25To31S05G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨28159, 50000⟩
    sWit := ⟨6931, 10000⟩
    tWit := ⟨6931, 10000⟩
    c := ⟨3, 2⟩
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
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4559, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4559, 12800⟩, tR := ⟨103, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨449, 1000⟩, smooth := some (.line, .exact) },
      { tL := ⟨449, 1000⟩, tR := ⟨1967, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1967, 4000⟩, tR := ⟨1069, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1069, 2000⟩, tR := ⟨2309, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2309, 4000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S05G2 : SupportHGroupSpec :=
  { hLo := ⟨165267, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S05G2B0] }

def supTailN25To31Strip05 : SupportStripSpec :=
  { rhoLo := ⟨469, 160⟩
    rhoHi := ⟨131, 40⟩
    R := ⟨181, 20⟩
    bRhoHiLo := ⟨6576947, 12500000⟩
    bRhoHiHi := ⟨526155761, 1000000000⟩
    bRhoLoHi := ⟨114210569, 200000000⟩
    sRhoLo := ⟨814671, 200000⟩
    hGroups := [supTailN25To31S05G0, supTailN25To31S05G1, supTailN25To31S05G2] }

def supTailN25To31S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨96107, 100000⟩
    sWit := ⟨2149, 2000⟩
    tWit := ⟨2149, 2000⟩
    c := ⟨29, 20⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨671, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 12800⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨1613, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4459, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4459, 12800⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨873, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨873, 2000⟩, tR := ⟨3859, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3859, 8000⟩, tR := ⟨2113, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2113, 4000⟩, tR := ⟨4593, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4593, 8000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨5685, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5685, 8192⟩, tR := ⟨3021, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3021, 4096⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨1689, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1689, 2048⟩, tR := ⟨7113, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7113, 8192⟩, tR := ⟨3735, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3735, 4096⟩, tR := ⟨7827, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7827, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S06G0 : SupportHGroupSpec :=
  { hLo := ⟨27633, 100000⟩
    hHi := ⟨127633, 200000⟩
    subcells := [supTailN25To31S06G0B0] }

def supTailN25To31S06G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7699, 10000⟩
    sWit := ⟨6707, 10000⟩
    tWit := ⟨6707, 10000⟩
    c := ⟨27, 20⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1709, 12800⟩, tR := ⟨3921, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3921, 25600⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨4927, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4927, 25600⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨6939, 25600⟩, tR := ⟨3721, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨2381, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2381, 6400⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨107, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨107, 256⟩, tR := ⟨3667, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3667, 8000⟩, tR := ⟨15961, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15961, 32000⟩, tR := ⟨8627, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8627, 16000⟩, tR := ⟨18547, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18547, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨5685, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5685, 8192⟩, tR := ⟨3021, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3021, 4096⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨1689, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1689, 2048⟩, tR := ⟨7113, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7113, 8192⟩, tR := ⟨3735, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3735, 4096⟩, tR := ⟨7827, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7827, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S06G1 : SupportHGroupSpec :=
  { hLo := ⟨127633, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S06G1B0] }

def supTailN25To31Strip06 : SupportStripSpec :=
  { rhoLo := ⟨131, 40⟩
    rhoHi := ⟨579, 160⟩
    R := ⟨779, 80⟩
    bRhoHiLo := ⟨48710881, 100000000⟩
    bRhoHiHi := ⟨487108811, 1000000000⟩
    bRhoLoHi := ⟨526155761, 1000000000⟩
    sRhoLo := ⟨4327311, 1000000⟩
    hGroups := [supTailN25To31S06G0, supTailN25To31S06G1] }

def supTailN25To31S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24191, 25000⟩
    sWit := ⟨3261, 5000⟩
    tWit := ⟨3261, 5000⟩
    c := ⟨49, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨1991, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨1991, 5120⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨7509, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7509, 16000⟩, tR := ⟨32447, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32447, 64000⟩, tR := ⟨17429, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17429, 32000⟩, tR := ⟨37269, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37269, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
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

def supTailN25To31S07G0 : SupportHGroupSpec :=
  { hLo := ⟨6309, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S07G0B0] }

def supTailN25To31Strip07 : SupportStripSpec :=
  { rhoLo := ⟨579, 160⟩
    rhoHi := ⟨317, 80⟩
    R := ⟨417, 40⟩
    bRhoHiLo := ⟨452954503, 1000000000⟩
    bRhoHiHi := ⟨56619313, 125000000⟩
    bRhoLoHi := ⟨487108811, 1000000000⟩
    sRhoLo := ⟨4592967, 1000000⟩
    hGroups := [supTailN25To31S07G0] }

def supTailN25To31S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97267, 100000⟩
    sWit := ⟨3211, 5000⟩
    tWit := ⟨3211, 5000⟩
    c := ⟨23, 20⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨5029, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5029, 12800⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨1871, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1871, 4000⟩, tR := ⟨8093, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8093, 16000⟩, tR := ⟨4351, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4351, 8000⟩, tR := ⟨9311, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9311, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨6415, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6415, 9216⟩, tR := ⟨1691, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2304⟩, tR := ⟨2371, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2371, 3072⟩, tR := ⟨3731, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3731, 4608⟩, tR := ⟨7811, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7811, 9216⟩, tR := ⟨85, 96⟩, smooth := some (.curve, .upper) },
      { tL := ⟨85, 96⟩, tR := ⟨8509, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8509, 9216⟩, tR := ⟨4429, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4429, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S08G0 : SupportHGroupSpec :=
  { hLo := ⟨11611, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S08G0B0] }

def supTailN25To31Strip08 : SupportStripSpec :=
  { rhoLo := ⟨317, 80⟩
    rhoHi := ⟨689, 160⟩
    R := ⟨889, 80⟩
    bRhoHiLo := ⟨211454121, 500000000⟩
    bRhoHiHi := ⟨422908243, 1000000000⟩
    bRhoLoHi := ⟨56619313, 125000000⟩
    sRhoLo := ⟨4868409, 1000000⟩
    hGroups := [supTailN25To31S08G0] }

def supTailN25To31S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97661, 100000⟩
    sWit := ⟨3167, 5000⟩
    tWit := ⟨3167, 5000⟩
    c := ⟨43, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨751, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨2527, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2527, 6400⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨3767, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3767, 8000⟩, tR := ⟨16261, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16261, 32000⟩, tR := ⟨8727, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8727, 16000⟩, tR := ⟨18647, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18647, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨5755, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5755, 8192⟩, tR := ⟨3051, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3051, 4096⟩, tR := ⟨6449, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6449, 8192⟩, tR := ⟨1699, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1699, 2048⟩, tR := ⟨7143, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7143, 8192⟩, tR := ⟨3745, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3745, 4096⟩, tR := ⟨7837, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7837, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S09G0 : SupportHGroupSpec :=
  { hLo := ⟨4301, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S09G0B0] }

def supTailN25To31Strip09 : SupportStripSpec :=
  { rhoLo := ⟨689, 160⟩
    rhoHi := ⟨93, 20⟩
    R := ⟨59, 5⟩
    bRhoHiLo := ⟨1981639, 5000000⟩
    bRhoHiHi := ⟨396327801, 1000000000⟩
    bRhoLoHi := ⟨422908243, 1000000000⟩
    sRhoLo := ⟨2576033, 500000⟩
    hGroups := [supTailN25To31S09G0] }

def supTailN25To31S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9823, 10000⟩
    sWit := ⟨10717, 10000⟩
    tWit := ⟨10717, 10000⟩
    c := ⟨41, 40⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨719, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9527, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9527, 25600⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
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

def supTailN25To31S10G0 : SupportHGroupSpec :=
  { hLo := ⟨3747, 20000⟩
    hHi := ⟨23747, 40000⟩
    subcells := [supTailN25To31S10G0B0] }

def supTailN25To31S10G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨80471, 100000⟩
    sWit := ⟨6231, 10000⟩
    tWit := ⟨6231, 10000⟩
    c := ⟨19, 20⟩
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
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨10311, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10311, 25600⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 16⟩, tR := ⟨225, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨225, 512⟩, tR := ⟨7609, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7609, 16000⟩, tR := ⟨32747, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32747, 64000⟩, tR := ⟨17529, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17529, 32000⟩, tR := ⟨37369, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37369, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.line, .upper) },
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

def supTailN25To31S10G1 : SupportHGroupSpec :=
  { hLo := ⟨23747, 40000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S10G1B0] }

def supTailN25To31Strip10 : SupportStripSpec :=
  { rhoLo := ⟨93, 20⟩
    rhoHi := ⟨427, 80⟩
    R := ⟨527, 40⟩
    bRhoHiLo := ⟨70310479, 200000000⟩
    bRhoHiHi := ⟨87888099, 250000000⟩
    bRhoLoHi := ⟨396327801, 1000000000⟩
    sRhoLo := ⟨1088531, 200000⟩
    hGroups := [supTailN25To31S10G0, supTailN25To31S10G1] }

def supTailN25To31S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨49307, 50000⟩
    sWit := ⟨6071, 10000⟩
    tWit := ⟨6071, 10000⟩
    c := ⟨17, 20⟩
    tau := ⟨39, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨799, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨799, 12800⟩, tR := ⟨699, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨699, 6400⟩, tR := ⟨1997, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1997, 12800⟩, tR := ⟨649, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨649, 3200⟩, tR := ⟨639, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨639, 2560⟩, tR := ⟨1897, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1897, 6400⟩, tR := ⟨4393, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4393, 12800⟩, tR := ⟨39, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨39, 100⟩, tR := ⟨113, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨113, 256⟩, tR := ⟨227, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨227, 512⟩, tR := ⟨57, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 128⟩, tR := ⟨1921, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1921, 4000⟩, tR := ⟨8243, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8243, 16000⟩, tR := ⟨4401, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4401, 8000⟩, tR := ⟨9361, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9361, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN25To31S11G0 : SupportHGroupSpec :=
  { hLo := ⟨16597, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S11G0B0] }

def supTailN25To31Strip11 : SupportStripSpec :=
  { rhoLo := ⟨427, 80⟩
    rhoHi := ⟨241, 40⟩
    R := ⟨291, 20⟩
    bRhoHiLo := ⟨157717867, 500000000⟩
    bRhoHiHi := ⟨63087147, 200000000⟩
    bRhoLoHi := ⟨87888099, 250000000⟩
    sRhoLo := ⟨1510151, 250000⟩
    hGroups := [supTailN25To31S11G0] }

def supTailN25To31S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨99083, 100000⟩
    sWit := ⟨2947, 5000⟩
    tWit := ⟨2947, 5000⟩
    c := ⟨7, 10⟩
    tau := ⟨11, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨879, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨879, 12800⟩, tR := ⟨779, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨779, 6400⟩, tR := ⟨2237, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2237, 12800⟩, tR := ⟨729, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨729, 3200⟩, tR := ⟨719, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨719, 2560⟩, tR := ⟨2137, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2137, 6400⟩, tR := ⟨4953, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4953, 12800⟩, tR := ⟨11, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨11, 25⟩, tR := ⟨231, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨231, 512⟩, tR := ⟨29, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 64⟩, tR := ⟨233, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨233, 512⟩, tR := ⟨7809, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7809, 16000⟩, tR := ⟨33347, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨33347, 64000⟩, tR := ⟨17729, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17729, 32000⟩, tR := ⟨37569, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37569, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16611, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16611, 25600⟩, tR := ⟨347, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨87, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨349, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨6607, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6607, 9216⟩, tR := ⟨1733, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1733, 2304⟩, tR := ⟨2419, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2419, 3072⟩, tR := ⟨3791, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3791, 4608⟩, tR := ⟨7907, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7907, 9216⟩, tR := ⟨343, 384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨343, 384⟩, tR := ⟨8557, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8557, 9216⟩, tR := ⟨4441, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4441, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN25To31S12G0 : SupportHGroupSpec :=
  { hLo := ⟨13513, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN25To31S12G0B0] }

def supTailN25To31Strip12 : SupportStripSpec :=
  { rhoLo := ⟨241, 40⟩
    rhoHi := ⟨37, 5⟩
    R := ⟨173, 10⟩
    bRhoHiLo := ⟨16316279, 62500000⟩
    bRhoHiHi := ⟨52212093, 200000000⟩
    bRhoLoHi := ⟨63087147, 200000000⟩
    sRhoLo := ⟨6655871, 1000000⟩
    hGroups := [supTailN25To31S12G0] }

def supTailN25To31Cover : SupportCoverSpec :=
  { ns := [25, 26, 27, 28, 29, 30, 31]
    rhoStart := ⟨19, 10⟩
    rhoEnd := ⟨37, 5⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN25To31Strip00, supTailN25To31Strip01, supTailN25To31Strip02, supTailN25To31Strip03, supTailN25To31Strip04, supTailN25To31Strip05, supTailN25To31Strip06, supTailN25To31Strip07, supTailN25To31Strip08, supTailN25To31Strip09, supTailN25To31Strip10, supTailN25To31Strip11, supTailN25To31Strip12] }

end BerryEsseen
