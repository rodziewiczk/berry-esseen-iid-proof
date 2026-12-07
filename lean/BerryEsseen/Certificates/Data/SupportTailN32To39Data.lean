module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `32 ≤ n ≤ 39` on `[19/10, 83/10]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN32To39S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37081, 50000⟩
    sWit := ⟨5329, 5000⟩
    tWit := ⟨5329, 5000⟩
    c := ⟨11, 5⟩
    tau := ⟨23, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨743, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨743, 25600⟩, tR := ⟨543, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 12800⟩, tR := ⟨443, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨443, 6400⟩, tR := ⟨1229, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1229, 12800⟩, tR := ⟨393, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨393, 3200⟩, tR := ⟨383, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨383, 2560⟩, tR := ⟨1129, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1129, 6400⟩, tR := ⟨2601, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2601, 12800⟩, tR := ⟨23, 100⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) }
    ]
    highPanels := [
      { tL := ⟨23, 100⟩, tR := ⟨10613, 38400⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨10613, 38400⟩, tR := ⟨6197, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨6197, 19200⟩, tR := ⟨189, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨189, 512⟩, tR := ⟨95, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨6759, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨6759, 16000⟩, tR := ⟨30197, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30197, 64000⟩, tR := ⟨16679, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16679, 32000⟩, tR := ⟨36519, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36519, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨4971, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4971, 7168⟩, tR := ⟨667, 896⟩, smooth := some (.curve, .upper) },
      { tL := ⟨667, 896⟩, tR := ⟨5701, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5701, 7168⟩, tR := ⟨3033, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 3584⟩, tR := ⟨6431, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6431, 7168⟩, tR := ⟨1699, 1792⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1699, 1792⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S00G0 : SupportHGroupSpec :=
  { hLo := ⟨47619, 100000⟩
    hHi := ⟨147619, 200000⟩
    subcells := [supTailN32To39S00G0B0] }

def supTailN32To39S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6747, 10000⟩
    sWit := ⟨1783, 2000⟩
    tWit := ⟨1783, 2000⟩
    c := ⟨83, 40⟩
    tau := ⟨6, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨759, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨759, 25600⟩, tR := ⟨559, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨559, 12800⟩, tR := ⟨1477, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1477, 25600⟩, tR := ⟨459, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨459, 6400⟩, tR := ⟨439, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨439, 5120⟩, tR := ⟨1277, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1277, 12800⟩, tR := ⟨409, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨409, 3200⟩, tR := ⟨399, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨399, 2560⟩, tR := ⟨1177, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1177, 6400⟩, tR := ⟨2713, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2713, 12800⟩, tR := ⟨6, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨6, 25⟩, tR := ⟨1359, 5120⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨1359, 5120⟩, tR := ⟨3723, 12800⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨3723, 12800⟩, tR := ⟨2187, 6400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2187, 6400⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨7059, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7059, 16000⟩, tR := ⟨31097, 64000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31097, 64000⟩, tR := ⟨16979, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16979, 32000⟩, tR := ⟨36819, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36819, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨5031, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5031, 7168⟩, tR := ⟨2693, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2693, 3584⟩, tR := ⟨5741, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5741, 7168⟩, tR := ⟨381, 448⟩, smooth := some (.curve, .upper) },
      { tL := ⟨381, 448⟩, tR := ⟨6451, 7168⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6451, 7168⟩, tR := ⟨3403, 3584⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3403, 3584⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S00G1 : SupportHGroupSpec :=
  { hLo := ⟨147619, 200000⟩
    hHi := ⟨347619, 400000⟩
    subcells := [supTailN32To39S00G1B0] }

def supTailN32To39S00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨49473, 100000⟩
    sWit := ⟨1547, 2000⟩
    tWit := ⟨1547, 2000⟩
    c := ⟨41, 20⟩
    tau := ⟨1, 4⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨31, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨31, 1024⟩, tR := ⟨23, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨23, 512⟩, tR := ⟨61, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨61, 1024⟩, tR := ⟨19, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨19, 256⟩, tR := ⟨91, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨91, 1024⟩, tR := ⟨53, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨53, 512⟩, tR := ⟨121, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨121, 1024⟩, tR := ⟨17, 128⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨17, 128⟩, tR := ⟨83, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨83, 512⟩, tR := ⟨49, 256⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨49, 256⟩, tR := ⟨113, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨113, 512⟩, tR := ⟨241, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨241, 1024⟩, tR := ⟨1, 4⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨1, 4⟩, tR := ⟨281, 1024⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨281, 1024⟩, tR := ⟨153, 512⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨153, 512⟩, tR := ⟨331, 1024⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨331, 1024⟩, tR := ⟨89, 256⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨89, 256⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S00G2 : SupportHGroupSpec :=
  { hLo := ⟨347619, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S00G2B0] }

def supTailN32To39Strip00 : SupportStripSpec :=
  { rhoLo := ⟨19, 10⟩
    rhoHi := ⟨21, 10⟩
    R := ⟨67, 10⟩
    bRhoHiLo := ⟨142278299, 200000000⟩
    bRhoHiHi := ⟨88923937, 125000000⟩
    bRhoLoHi := ⟨94209063, 125000000⟩
    sRhoLo := ⟨681469, 200000⟩
    hGroups := [supTailN32To39S00G0, supTailN32To39S00G1, supTailN32To39S00G2] }

def supTailN32To39S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨45027, 50000⟩
    sWit := ⟨458, 625⟩
    tWit := ⟨458, 625⟩
    c := ⟨15, 8⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨791, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨791, 25600⟩, tR := ⟨591, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 12800⟩, tR := ⟨1573, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1573, 25600⟩, tR := ⟨491, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨491, 6400⟩, tR := ⟨471, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨471, 5120⟩, tR := ⟨1373, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1373, 12800⟩, tR := ⟨3137, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3137, 25600⟩, tR := ⟨441, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨441, 3200⟩, tR := ⟨3919, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3919, 25600⟩, tR := ⟨431, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨431, 2560⟩, tR := ⟨4701, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4701, 25600⟩, tR := ⟨1273, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1273, 6400⟩, tR := ⟨2937, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2937, 12800⟩, tR := ⟨1253, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1253, 5120⟩, tR := ⟨13, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2189, 7680⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨2189, 7680⟩, tR := ⟨5953, 19200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨5953, 19200⟩, tR := ⟨4289, 12800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4289, 12800⟩, tR := ⟨3457, 9600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨3457, 9600⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨5959, 12800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨5959, 12800⟩, tR := ⟨3309, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3309, 6400⟩, tR := ⟨7277, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7277, 12800⟩, tR := ⟨15213, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15213, 25600⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S01G0 : SupportHGroupSpec :=
  { hLo := ⟨21739, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S01G0B0] }

def supTailN32To39Strip01 : SupportStripSpec :=
  { rhoLo := ⟨21, 10⟩
    rhoHi := ⟨23, 10⟩
    R := ⟨71, 10⟩
    bRhoHiLo := ⟨672772613, 1000000000⟩
    bRhoHiHi := ⟨336386307, 500000000⟩
    bRhoLoHi := ⟨88923937, 125000000⟩
    sRhoLo := ⟨1761391, 500000⟩
    hGroups := [supTailN32To39S01G0] }

def supTailN32To39S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨22913, 25000⟩
    sWit := ⟨3593, 5000⟩
    tWit := ⟨3593, 5000⟩
    c := ⟨71, 40⟩
    tau := ⟨27, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨807, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨807, 25600⟩, tR := ⟨607, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 12800⟩, tR := ⟨1621, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1621, 25600⟩, tR := ⟨507, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨507, 6400⟩, tR := ⟨487, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨487, 5120⟩, tR := ⟨1421, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1421, 12800⟩, tR := ⟨457, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨457, 3200⟩, tR := ⟨447, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨447, 2560⟩, tR := ⟨1321, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1321, 6400⟩, tR := ⟨3049, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3049, 12800⟩, tR := ⟨27, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨27, 100⟩, tR := ⟨751, 2560⟩, smooth := some ((.coord .poly6 .poly4 .right), .exact) },
      { tL := ⟨751, 2560⟩, tR := ⟨2027, 6400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨2027, 6400⟩, tR := ⟨1163, 3200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨1163, 3200⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨1821, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1821, 4000⟩, tR := ⟨7943, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7943, 16000⟩, tR := ⟨4301, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4301, 8000⟩, tR := ⟨9261, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9261, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S02G0 : SupportHGroupSpec :=
  { hLo := ⟨2, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S02G0B0] }

def supTailN32To39Strip02 : SupportStripSpec :=
  { rhoLo := ⟨23, 10⟩
    rhoHi := ⟨5, 2⟩
    R := ⟨15, 2⟩
    bRhoHiLo := ⟨39841163, 62500000⟩
    bRhoHiHi := ⟨637458609, 1000000000⟩
    bRhoLoHi := ⟨336386307, 500000000⟩
    sRhoLo := ⟨729109, 200000⟩
    hGroups := [supTailN32To39S02G0] }

def supTailN32To39S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨92889, 100000⟩
    sWit := ⟨7061, 10000⟩
    tWit := ⟨7061, 10000⟩
    c := ⟨67, 40⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨823, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨823, 25600⟩, tR := ⟨623, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 12800⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1469, 12800⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨473, 3200⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨463, 2560⟩, tR := ⟨1369, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1369, 6400⟩, tR := ⟨3161, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨12443, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨12443, 38400⟩, tR := ⟨7067, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨7067, 19200⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S03G0 : SupportHGroupSpec :=
  { hLo := ⟨37037, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S03G0B0] }

def supTailN32To39Strip03 : SupportStripSpec :=
  { rhoLo := ⟨5, 2⟩
    rhoHi := ⟨27, 10⟩
    R := ⟨79, 10⟩
    bRhoHiLo := ⟨605121479, 1000000000⟩
    bRhoHiHi := ⟨15128037, 25000000⟩
    bRhoLoHi := ⟨637458609, 1000000000⟩
    sRhoLo := ⟨3774917, 1000000⟩
    hGroups := [supTailN32To39S03G0] }

def supTailN32To39S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18931, 20000⟩
    sWit := ⟨2143, 2000⟩
    tWit := ⟨2143, 2000⟩
    c := ⟨33, 20⟩
    tau := ⟨27, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨807, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨807, 25600⟩, tR := ⟨607, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 12800⟩, tR := ⟨507, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨507, 6400⟩, tR := ⟨1421, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1421, 12800⟩, tR := ⟨457, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨457, 3200⟩, tR := ⟨447, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨447, 2560⟩, tR := ⟨1321, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1321, 6400⟩, tR := ⟨3049, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3049, 12800⟩, tR := ⟨27, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨27, 100⟩, tR := ⟨4153, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4153, 12800⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨195, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨195, 512⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨1721, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1721, 4000⟩, tR := ⟨7643, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7643, 16000⟩, tR := ⟨4201, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4201, 8000⟩, tR := ⟨9161, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9161, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S04G0 : SupportHGroupSpec :=
  { hLo := ⟨16129, 50000⟩
    hHi := ⟨66129, 100000⟩
    subcells := [supTailN32To39S04G0B0] }

def supTailN32To39S04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37507, 50000⟩
    sWit := ⟨8483, 10000⟩
    tWit := ⟨8483, 10000⟩
    c := ⟨8, 5⟩
    tau := ⟨27, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨807, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨807, 25600⟩, tR := ⟨607, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨607, 12800⟩, tR := ⟨1621, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1621, 25600⟩, tR := ⟨507, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨507, 6400⟩, tR := ⟨487, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨487, 5120⟩, tR := ⟨1421, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1421, 12800⟩, tR := ⟨457, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨457, 3200⟩, tR := ⟨447, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨447, 2560⟩, tR := ⟨1321, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1321, 6400⟩, tR := ⟨3049, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3049, 12800⟩, tR := ⟨27, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨27, 100⟩, tR := ⟨1489, 4800⟩, smooth := some (.line, .exact) },
      { tL := ⟨1489, 4800⟩, tR := ⟨841, 2400⟩, smooth := some (.line, .exact) },
      { tL := ⟨841, 2400⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨3517, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3517, 8000⟩, tR := ⟨15511, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15511, 32000⟩, tR := ⟨8477, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8477, 16000⟩, tR := ⟨18397, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18397, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S04G1 : SupportHGroupSpec :=
  { hLo := ⟨66129, 100000⟩
    hHi := ⟨166129, 200000⟩
    subcells := [supTailN32To39S04G1B0] }

def supTailN32To39S04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨55681, 100000⟩
    sWit := ⟨7019, 10000⟩
    tWit := ⟨7019, 10000⟩
    c := ⟨31, 20⟩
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
      { tL := ⟨1669, 25600⟩, tR := ⟨523, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨523, 6400⟩, tR := ⟨503, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨503, 5120⟩, tR := ⟨1469, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1469, 12800⟩, tR := ⟨3361, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3361, 25600⟩, tR := ⟨473, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨473, 3200⟩, tR := ⟨4207, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4207, 25600⟩, tR := ⟨463, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨463, 2560⟩, tR := ⟨9683, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9683, 51200⟩, tR := ⟨5053, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5053, 25600⟩, tR := ⟨10529, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10529, 51200⟩, tR := ⟨1369, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1369, 6400⟩, tR := ⟨455, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨455, 2048⟩, tR := ⟨5899, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5899, 25600⟩, tR := ⟨12221, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12221, 51200⟩, tR := ⟨3161, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3161, 12800⟩, tR := ⟨13067, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨13067, 51200⟩, tR := ⟨1349, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1349, 5120⟩, tR := ⟨7, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨4619, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨4619, 15360⟩, tR := ⟨12343, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨12343, 38400⟩, tR := ⟨8759, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨8759, 25600⟩, tR := ⟨6967, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨6967, 19200⟩, tR := ⟨29459, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨29459, 76800⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨54961, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨54961, 128000⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨76649, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨76649, 128000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S04G2 : SupportHGroupSpec :=
  { hLo := ⟨166129, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S04G2B0] }

def supTailN32To39Strip04 : SupportStripSpec :=
  { rhoLo := ⟨27, 10⟩
    rhoHi := ⟨31, 10⟩
    R := ⟨87, 10⟩
    bRhoHiLo := ⟨21928541, 40000000⟩
    bRhoHiHi := ⟨274106763, 500000000⟩
    bRhoLoHi := ⟨15128037, 25000000⟩
    sRhoLo := ⟨1955121, 500000⟩
    hGroups := [supTailN32To39S04G0, supTailN32To39S04G1, supTailN32To39S04G2] }

def supTailN32To39S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨11979, 12500⟩
    sWit := ⟨10741, 10000⟩
    tWit := ⟨10741, 10000⟩
    c := ⟨3, 2⟩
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
      { tL := ⟨1369, 6400⟩, tR := ⟨3161, 12800⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨3161, 12800⟩, tR := ⟨7, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨2121, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2121, 6400⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨3467, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3467, 8000⟩, tR := ⟨15361, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15361, 32000⟩, tR := ⟨8427, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8427, 16000⟩, tR := ⟨18347, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18347, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN32To39S05G0 : SupportHGroupSpec :=
  { hLo := ⟨28571, 100000⟩
    hHi := ⟨128571, 200000⟩
    subcells := [supTailN32To39S05G0B0] }

def supTailN32To39S05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨76599, 100000⟩
    sWit := ⟨3377, 5000⟩
    tWit := ⟨3377, 5000⟩
    c := ⟨7, 5⟩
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
      { tL := ⟨2617, 10240⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨677, 2560⟩, tR := ⟨2799, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨2799, 10240⟩, tR := ⟨289, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨163, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 512⟩, tR := ⟨431, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨431, 1280⟩, tR := ⟨909, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨909, 2560⟩, tR := ⟨239, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨239, 640⟩, tR := ⟨1003, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1003, 2560⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨13909, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨13909, 32000⟩, tR := ⟨1821, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1821, 4000⟩, tR := ⟨15227, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15227, 32000⟩, tR := ⟨7943, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7943, 16000⟩, tR := ⟨3309, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3309, 6400⟩, tR := ⟨4301, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4301, 8000⟩, tR := ⟨17863, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17863, 32000⟩, tR := ⟨9261, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9261, 16000⟩, tR := ⟨19181, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨19181, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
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

def supTailN32To39S05G1 : SupportHGroupSpec :=
  { hLo := ⟨128571, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S05G1B0] }

def supTailN32To39Strip05 : SupportStripSpec :=
  { rhoLo := ⟨31, 10⟩
    rhoHi := ⟨7, 2⟩
    R := ⟨19, 2⟩
    bRhoHiLo := ⟨1, 2⟩
    bRhoHiHi := ⟨1, 2⟩
    bRhoLoHi := ⟨274106763, 500000000⟩
    sRhoLo := ⟨4196427, 1000000⟩
    hGroups := [supTailN32To39S05G0, supTailN32To39S05G1] }

def supTailN32To39S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨96657, 100000⟩
    sWit := ⟨3271, 5000⟩
    tWit := ⟨3271, 5000⟩
    c := ⟨5, 4⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨2261, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2261, 51200⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨1661, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1661, 12800⟩, tR := ⟨3809, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3809, 25600⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨537, 3200⟩, tR := ⟨4783, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4783, 25600⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨12001, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12001, 51200⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨519, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨519, 2048⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6731, 25600⟩, tR := ⟨3609, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3609, 12800⟩, tR := ⟨14923, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨14923, 51200⟩, tR := ⟨1541, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨17713, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨17713, 51200⟩, tR := ⟨9521, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9521, 25600⟩, tR := ⟨20371, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨20371, 51200⟩, tR := ⟨217, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨217, 512⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨7459, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7459, 16000⟩, tR := ⟨32297, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32297, 64000⟩, tR := ⟨17379, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17379, 32000⟩, tR := ⟨37219, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37219, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨5727, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5727, 8192⟩, tR := ⟨3039, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3039, 4096⟩, tR := ⟨6429, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6429, 8192⟩, tR := ⟨1695, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1695, 2048⟩, tR := ⟨7131, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7131, 8192⟩, tR := ⟨3741, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3741, 4096⟩, tR := ⟨7833, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7833, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S06G0 : SupportHGroupSpec :=
  { hLo := ⟨25641, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S06G0B0] }

def supTailN32To39Strip06 : SupportStripSpec :=
  { rhoLo := ⟨7, 2⟩
    rhoHi := ⟨39, 10⟩
    R := ⟨103, 10⟩
    bRhoHiLo := ⟨229418947, 500000000⟩
    bRhoHiHi := ⟨91767579, 200000000⟩
    bRhoLoHi := ⟨1, 2⟩
    sRhoLo := ⟨9, 2⟩
    hGroups := [supTailN32To39S06G0] }

def supTailN32To39S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97259, 100000⟩
    sWit := ⟨6423, 10000⟩
    tWit := ⟨6423, 10000⟩
    c := ⟨23, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨1957, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1957, 25600⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨9827, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9827, 25600⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨7509, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7509, 16000⟩, tR := ⟨32447, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32447, 64000⟩, tR := ⟨17429, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17429, 32000⟩, tR := ⟨37269, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37269, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨5741, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5741, 8192⟩, tR := ⟨3045, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3045, 4096⟩, tR := ⟨6439, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6439, 8192⟩, tR := ⟨1697, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1697, 2048⟩, tR := ⟨7137, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7137, 8192⟩, tR := ⟨3743, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3743, 4096⟩, tR := ⟨7835, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S07G0 : SupportHGroupSpec :=
  { hLo := ⟨4651, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S07G0B0] }

def supTailN32To39Strip07 : SupportStripSpec :=
  { rhoLo := ⟨39, 10⟩
    rhoHi := ⟨43, 10⟩
    R := ⟨111, 10⟩
    bRhoHiLo := ⟨211710923, 500000000⟩
    bRhoHiHi := ⟨423421847, 1000000000⟩
    bRhoLoHi := ⟨91767579, 200000000⟩
    sRhoLo := ⟨192707, 40000⟩
    hGroups := [supTailN32To39S07G0] }

def supTailN32To39S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97711, 100000⟩
    sWit := ⟨3161, 5000⟩
    tWit := ⟨3161, 5000⟩
    c := ⟨43, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨993, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨993, 2560⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨1871, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1871, 4000⟩, tR := ⟨8093, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8093, 16000⟩, tR := ⟨4351, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4351, 8000⟩, tR := ⟨9311, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9311, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S08G0 : SupportHGroupSpec :=
  { hLo := ⟨5319, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S08G0B0] }

def supTailN32To39Strip08 : SupportStripSpec :=
  { rhoLo := ⟨43, 10⟩
    rhoHi := ⟨47, 10⟩
    R := ⟨119, 10⟩
    bRhoHiLo := ⟨39271763, 100000000⟩
    bRhoHiHi := ⟨392717631, 1000000000⟩
    bRhoLoHi := ⟨423421847, 1000000000⟩
    sRhoLo := ⟨5146843, 1000000⟩
    hGroups := [supTailN32To39S08G0] }

def supTailN32To39S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨98059, 100000⟩
    sWit := ⟨3117, 5000⟩
    tWit := ⟨3117, 5000⟩
    c := ⟨1, 1⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨147, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨147, 2560⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨499, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨499, 1280⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨3767, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3767, 8000⟩, tR := ⟨16261, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16261, 32000⟩, tR := ⟨8727, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8727, 16000⟩, tR := ⟨18647, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18647, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨5741, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5741, 8192⟩, tR := ⟨3045, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3045, 4096⟩, tR := ⟨6439, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6439, 8192⟩, tR := ⟨1697, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1697, 2048⟩, tR := ⟨7137, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7137, 8192⟩, tR := ⟨3743, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3743, 4096⟩, tR := ⟨7835, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7835, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S09G0 : SupportHGroupSpec :=
  { hLo := ⟨19607, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S09G0B0] }

def supTailN32To39Strip09 : SupportStripSpec :=
  { rhoLo := ⟨47, 10⟩
    rhoHi := ⟨51, 10⟩
    R := ⟨127, 10⟩
    bRhoHiLo := ⟨182952331, 500000000⟩
    bRhoHiHi := ⟨365904663, 1000000000⟩
    bRhoLoHi := ⟨392717631, 1000000000⟩
    sRhoLo := ⟨1097087, 200000⟩
    hGroups := [supTailN32To39S09G0] }

def supTailN32To39S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨49277, 50000⟩
    sWit := ⟨5347, 5000⟩
    tWit := ⟨5347, 5000⟩
    c := ⟨37, 40⟩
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
      { tL := ⟨17, 50⟩, tR := ⟨9627, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9627, 25600⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨7309, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7309, 16000⟩, tR := ⟨31847, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31847, 64000⟩, tR := ⟨17229, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17229, 32000⟩, tR := ⟨37069, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37069, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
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

def supTailN32To39S10G0 : SupportHGroupSpec :=
  { hLo := ⟨16949, 100000⟩
    hHi := ⟨116949, 200000⟩
    subcells := [supTailN32To39S10G0B0] }

def supTailN32To39S10G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨40561, 50000⟩
    sWit := ⟨6129, 10000⟩
    tWit := ⟨6129, 10000⟩
    c := ⟨7, 8⟩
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
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨10183, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10183, 25600⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 16⟩, tR := ⟨225, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨225, 512⟩, tR := ⟨7609, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7609, 16000⟩, tR := ⟨32747, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32747, 64000⟩, tR := ⟨17529, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17529, 32000⟩, tR := ⟨37369, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37369, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨5853, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5853, 8192⟩, tR := ⟨3093, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3093, 4096⟩, tR := ⟨6519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6519, 8192⟩, tR := ⟨1713, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1713, 2048⟩, tR := ⟨7185, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7185, 8192⟩, tR := ⟨3759, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3759, 4096⟩, tR := ⟨7851, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7851, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S10G1 : SupportHGroupSpec :=
  { hLo := ⟨116949, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S10G1B0] }

def supTailN32To39Strip10 : SupportStripSpec :=
  { rhoLo := ⟨51, 10⟩
    rhoHi := ⟨59, 10⟩
    R := ⟨143, 10⟩
    bRhoHiLo := ⟨8036689, 25000000⟩
    bRhoHiHi := ⟨321467561, 1000000000⟩
    bRhoLoHi := ⟨365904663, 1000000000⟩
    sRhoLo := ⟨5831809, 1000000⟩
    hGroups := [supTailN32To39S10G0, supTailN32To39S10G1] }

def supTailN32To39S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨618, 625⟩
    sWit := ⟨747, 1250⟩
    tWit := ⟨747, 1250⟩
    c := ⟨31, 40⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨783, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨783, 12800⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨10539, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10539, 25600⟩, tR := ⟨227, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨227, 512⟩, tR := ⟨57, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨57, 128⟩, tR := ⟨229, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨229, 512⟩, tR := ⟨25111, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨25111, 51200⟩, tR := ⟨13661, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13661, 25600⟩, tR := ⟨29533, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨29533, 51200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨5839, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5839, 8192⟩, tR := ⟨3087, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3087, 4096⟩, tR := ⟨6509, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6509, 8192⟩, tR := ⟨1711, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1711, 2048⟩, tR := ⟨7179, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7179, 8192⟩, tR := ⟨3757, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3757, 4096⟩, tR := ⟨7849, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7849, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S11G0 : SupportHGroupSpec :=
  { hLo := ⟨597, 4000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S11G0B0] }

def supTailN32To39Strip11 : SupportStripSpec :=
  { rhoLo := ⟨59, 10⟩
    rhoHi := ⟨67, 10⟩
    R := ⟨159, 10⟩
    bRhoHiLo := ⟨286275567, 1000000000⟩
    bRhoHiHi := ⟨17892223, 62500000⟩
    bRhoLoHi := ⟨321467561, 1000000000⟩
    sRhoLo := ⟨1308587, 200000⟩
    hGroups := [supTailN32To39S11G0] }

def supTailN32To39S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨12409, 12500⟩
    sWit := ⟨363, 625⟩
    tWit := ⟨363, 625⟩
    c := ⟨5, 8⟩
    tau := ⟨11, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1079, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1079, 25600⟩, tR := ⟨879, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨879, 12800⟩, tR := ⟨779, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨779, 6400⟩, tR := ⟨2237, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2237, 12800⟩, tR := ⟨729, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨729, 3200⟩, tR := ⟨719, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨719, 2560⟩, tR := ⟨2137, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2137, 6400⟩, tR := ⟨4953, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4953, 12800⟩, tR := ⟨11, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨11, 25⟩, tR := ⟨117, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨117, 256⟩, tR := ⟨235, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨235, 512⟩, tR := ⟨59, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 128⟩, tR := ⟨1971, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1971, 4000⟩, tR := ⟨8393, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8393, 16000⟩, tR := ⟨4451, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4451, 8000⟩, tR := ⟨9411, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9411, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨523, 800⟩, smooth := some (.line, .upper) },
      { tL := ⟨523, 800⟩, tR := ⟨11, 16⟩, smooth := some (.line, .upper) },
      { tL := ⟨11, 16⟩, tR := ⟨353, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨353, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨177, 256⟩, tR := ⟨743, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨743, 1024⟩, tR := ⟨389, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨389, 512⟩, tR := ⟨813, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨813, 1024⟩, tR := ⟨53, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨53, 64⟩, tR := ⟨883, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨883, 1024⟩, tR := ⟨459, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨459, 512⟩, tR := ⟨953, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨953, 1024⟩, tR := ⟨247, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨247, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN32To39S12G0 : SupportHGroupSpec :=
  { hLo := ⟨753, 6250⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN32To39S12G0B0] }

def supTailN32To39Strip12 : SupportStripSpec :=
  { rhoLo := ⟨67, 10⟩
    rhoHi := ⟨83, 10⟩
    R := ⟨191, 10⟩
    bRhoHiLo := ⟨234347157, 1000000000⟩
    bRhoHiHi := ⟨117173579, 500000000⟩
    bRhoLoHi := ⟨17892223, 62500000⟩
    sRhoLo := ⟨7272551, 1000000⟩
    hGroups := [supTailN32To39S12G0] }

def supTailN32To39Cover : SupportCoverSpec :=
  { ns := [32, 33, 34, 35, 36, 37, 38, 39]
    rhoStart := ⟨19, 10⟩
    rhoEnd := ⟨83, 10⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN32To39Strip00, supTailN32To39Strip01, supTailN32To39Strip02, supTailN32To39Strip03, supTailN32To39Strip04, supTailN32To39Strip05, supTailN32To39Strip06, supTailN32To39Strip07, supTailN32To39Strip08, supTailN32To39Strip09, supTailN32To39Strip10, supTailN32To39Strip11, supTailN32To39Strip12] }

end BerryEsseen
