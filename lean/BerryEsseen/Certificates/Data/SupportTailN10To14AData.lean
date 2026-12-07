module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN10To14AS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨13767, 20000⟩
    sWit := ⟨10631, 10000⟩
    tWit := ⟨10631, 10000⟩
    c := ⟨91, 40⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨687, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1337869383, 1099511627776⟩)) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨3, 8⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3, 8⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨16093, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16093, 38400⟩, tR := ⟨4409, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4409, 9600⟩, tR := ⟨6393, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6393, 12800⟩, tR := ⟨10361, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10361, 19200⟩, tR := ⟨4453, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4453, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS00G0 : SupportHGroupSpec :=
  { hLo := ⟨51343, 100000⟩
    hHi := ⟨151343, 200000⟩
    subcells := [supTailN10To14AS00G0B0] }

def supTailN10To14AS00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨523, 800⟩
    sWit := ⟨2249, 2500⟩
    tWit := ⟨2249, 2500⟩
    c := ⟨11, 5⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨1709, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨99, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨873, 2000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨873, 2000⟩, tR := ⟨3859, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3859, 8000⟩, tR := ⟨2113, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2113, 4000⟩, tR := ⟨4593, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4593, 8000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS00G1 : SupportHGroupSpec :=
  { hLo := ⟨151343, 200000⟩
    hHi := ⟨351343, 400000⟩
    subcells := [supTailN10To14AS00G1B0] }

def supTailN10To14AS00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨47801, 100000⟩
    sWit := ⟨3947, 5000⟩
    tWit := ⟨3947, 5000⟩
    c := ⟨17, 8⟩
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
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨103, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨207, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨7159, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7159, 16000⟩, tR := ⟨31397, 64000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31397, 64000⟩, tR := ⟨17079, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17079, 32000⟩, tR := ⟨36919, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36919, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS00G2 : SupportHGroupSpec :=
  { hLo := ⟨351343, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS00G2B0] }

def supTailN10To14AStrip00 : SupportStripSpec :=
  { rhoLo := ⟨15, 8⟩
    rhoHi := ⟨2493, 1280⟩
    R := ⟨4093, 640⟩
    bRhoHiLo := ⟨18581133, 25000000⟩
    bRhoHiHi := ⟨743245321, 1000000000⟩
    bRhoLoHi := ⟨189808499, 250000000⟩
    sRhoLo := ⟨3393467, 1000000⟩
    hGroups := [supTailN10To14AS00G0, supTailN10To14AS00G1, supTailN10To14AS00G2] }

def supTailN10To14AS01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨35713, 50000⟩
    sWit := ⟨5323, 5000⟩
    tWit := ⟨5323, 5000⟩
    c := ⟨9, 4⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨687, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨1578720605, 1099511627776⟩)) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨95, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨3, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 8⟩, tR := ⟨499, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨499, 1200⟩, tR := ⟨137, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨137, 300⟩, tR := ⟨199, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 400⟩, tR := ⟨323, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 600⟩, tR := ⟨139, 240⟩, smooth := some (.line, .exact) },
      { tL := ⟨139, 240⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS01G0 : SupportHGroupSpec :=
  { hLo := ⟨49497, 100000⟩
    hHi := ⟨149497, 200000⟩
    subcells := [supTailN10To14AS01G0B0] }

def supTailN10To14AS01G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨16607, 25000⟩
    sWit := ⟨8957, 10000⟩
    tWit := ⟨8957, 10000⟩
    c := ⟨17, 8⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨919, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨919, 25600⟩, tR := ⟨719, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨7059, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7059, 16000⟩, tR := ⟨31097, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31097, 64000⟩, tR := ⟨16979, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16979, 32000⟩, tR := ⟨36819, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36819, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨5699, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5699, 8192⟩, tR := ⟨3027, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3027, 4096⟩, tR := ⟨6409, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6409, 8192⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨7119, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7119, 8192⟩, tR := ⟨3737, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3737, 4096⟩, tR := ⟨7829, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7829, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS01G1 : SupportHGroupSpec :=
  { hLo := ⟨149497, 200000⟩
    hHi := ⟨349497, 400000⟩
    subcells := [supTailN10To14AS01G1B0] }

def supTailN10To14AS01G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨48639, 100000⟩
    sWit := ⟨1563, 2000⟩
    tWit := ⟨1563, 2000⟩
    c := ⟨21, 10⟩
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
      { tL := ⟨619, 6400⟩, tR := ⟨599, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 5120⟩, tR := ⟨1757, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS01G2 : SupportHGroupSpec :=
  { hLo := ⟨349497, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS01G2B0] }

def supTailN10To14AStrip01 : SupportStripSpec :=
  { rhoLo := ⟨2493, 1280⟩
    rhoHi := ⟨1293, 640⟩
    R := ⟨2093, 320⟩
    bRhoHiLo := ⟨145555611, 200000000⟩
    bRhoHiHi := ⟨90972257, 125000000⟩
    bRhoLoHi := ⟨743245321, 1000000000⟩
    sRhoLo := ⟨1717073, 500000⟩
    hGroups := [supTailN10To14AS01G0, supTailN10To14AS01G1, supTailN10To14AS01G2] }

def supTailN10To14AS02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨76343, 100000⟩
    sWit := ⟨2133, 2000⟩
    tWit := ⟨2133, 2000⟩
    c := ⟨43, 20⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨703, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2139812597, 1099511627776⟩)) },
      { tL := ⟨703, 12800⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨1709, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨95, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨3, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 8⟩, tR := ⟨499, 1200⟩, smooth := some (.line, .exact) },
      { tL := ⟨499, 1200⟩, tR := ⟨137, 300⟩, smooth := some (.line, .exact) },
      { tL := ⟨137, 300⟩, tR := ⟨199, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 400⟩, tR := ⟨323, 600⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 600⟩, tR := ⟨139, 240⟩, smooth := some (.line, .exact) },
      { tL := ⟨139, 240⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS02G0 : SupportHGroupSpec :=
  { hLo := ⟨1443, 3125⟩
    hHi := ⟨2284, 3125⟩
    subcells := [supTailN10To14AS02G0B0] }

def supTailN10To14AS02G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨68251, 200000⟩
    sWit := ⟨9179, 10000⟩
    tWit := ⟨9179, 10000⟩
    c := ⟨41, 20⟩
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
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨33061, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨33061, 76800⟩, tR := ⟨8993, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8993, 19200⟩, tR := ⟨12961, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12961, 25600⟩, tR := ⟨20897, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20897, 38400⟩, tR := ⟨8941, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8941, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS02G1B1 : SupportSubcellSpec :=
  { betaLo := ⟨68251, 200000⟩
    betaHi := ⟨68251, 100000⟩
    sWit := ⟨433, 400⟩
    tWit := ⟨1567, 2000⟩
    c := ⟨81, 40⟩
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
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨6633, 20480⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6633, 20480⟩, tR := ⟨13373, 40960⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨13373, 40960⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨953, 2560⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨953, 2560⟩, tR := ⟨101, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨13459, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨13459, 32000⟩, tR := ⟨1771, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨14877, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨14877, 32000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨3259, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3259, 6400⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨17713, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17713, 32000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨19131, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨19131, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16261, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16261, 25600⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨335, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨5713, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5713, 8192⟩, tR := ⟨3033, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3033, 4096⟩, tR := ⟨6419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6419, 8192⟩, tR := ⟨1693, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1693, 2048⟩, tR := ⟨13897, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13897, 16384⟩, tR := ⟨7125, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7125, 8192⟩, tR := ⟨14603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14603, 16384⟩, tR := ⟨3739, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3739, 4096⟩, tR := ⟨15309, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15309, 16384⟩, tR := ⟨7831, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7831, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS02G1 : SupportHGroupSpec :=
  { hLo := ⟨2284, 3125⟩
    hHi := ⟨5409, 6250⟩
    subcells := [supTailN10To14AS02G1B0, supTailN10To14AS02G1B1] }

def supTailN10To14AS02G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨25051, 50000⟩
    sWit := ⟨8299, 10000⟩
    tWit := ⟨8299, 10000⟩
    c := ⟨41, 20⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨33061, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨33061, 76800⟩, tR := ⟨8993, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8993, 19200⟩, tR := ⟨12961, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12961, 25600⟩, tR := ⟨20897, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20897, 38400⟩, tR := ⟨8941, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8941, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨6319, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6319, 9216⟩, tR := ⟨835, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨835, 1152⟩, tR := ⟨2347, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2347, 3072⟩, tR := ⟨3701, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3701, 4608⟩, tR := ⟨7763, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7763, 9216⟩, tR := ⟨677, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨677, 768⟩, tR := ⟨8485, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8485, 9216⟩, tR := ⟨4423, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4423, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS02G2 : SupportHGroupSpec :=
  { hLo := ⟨5409, 6250⟩
    hHi := ⟨11659, 12500⟩
    subcells := [supTailN10To14AS02G2B0] }

def supTailN10To14AS02G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨36061, 100000⟩
    sWit := ⟨807, 1000⟩
    tWit := ⟨807, 1000⟩
    c := ⟨41, 20⟩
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
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨33061, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨33061, 76800⟩, tR := ⟨8993, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8993, 19200⟩, tR := ⟨12961, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12961, 25600⟩, tR := ⟨20897, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20897, 38400⟩, tR := ⟨8941, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8941, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS02G3 : SupportHGroupSpec :=
  { hLo := ⟨11659, 12500⟩
    hHi := ⟨24159, 25000⟩
    subcells := [supTailN10To14AS02G3B0] }

def supTailN10To14AS02G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨643, 2500⟩
    sWit := ⟨1957, 2500⟩
    tWit := ⟨1957, 2500⟩
    c := ⟨81, 40⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨267, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨267, 10240⟩, tR := ⟨187, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨187, 5120⟩, tR := ⟨147, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨147, 2560⟩, tR := ⟨401, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1257, 5120⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1471, 5120⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨101, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨1771, 4000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS02G4 : SupportHGroupSpec :=
  { hLo := ⟨24159, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS02G4B0] }

def supTailN10To14AStrip02 : SupportStripSpec :=
  { rhoLo := ⟨1293, 640⟩
    rhoHi := ⟨693, 320⟩
    R := ⟨1093, 160⟩
    bRhoHiLo := ⟨139666803, 200000000⟩
    bRhoHiHi := ⟨10911469, 15625000⟩
    bRhoLoHi := ⟨90972257, 125000000⟩
    sRhoLo := ⟨868967, 250000⟩
    hGroups := [supTailN10To14AS02G0, supTailN10To14AS02G1, supTailN10To14AS02G2, supTailN10To14AS02G3, supTailN10To14AS02G4] }

def supTailN10To14AS03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨80961, 100000⟩
    sWit := ⟨427, 400⟩
    tWit := ⟨427, 400⟩
    c := ⟨41, 20⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨719, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨2785189035, 1099511627776⟩)) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨3, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 8⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨10687, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10687, 25600⟩, tR := ⟨2931, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2931, 6400⟩, tR := ⟨12761, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12761, 25600⟩, tR := ⟨6899, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6899, 12800⟩, tR := ⟨2967, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2967, 5120⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨6319, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6319, 9216⟩, tR := ⟨835, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨835, 1152⟩, tR := ⟨2347, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2347, 3072⟩, tR := ⟨3701, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3701, 4608⟩, tR := ⟨7763, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7763, 9216⟩, tR := ⟨677, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨677, 768⟩, tR := ⟨8485, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8485, 9216⟩, tR := ⟨4423, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4423, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS03G0 : SupportHGroupSpec :=
  { hLo := ⟨5409, 12500⟩
    hHi := ⟨17909, 25000⟩
    subcells := [supTailN10To14AS03G0B0] }

def supTailN10To14AS03G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨34887, 50000⟩
    sWit := ⟨881, 1000⟩
    tWit := ⟨881, 1000⟩
    c := ⟨39, 20⟩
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
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨33311, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨33311, 76800⟩, tR := ⟨9043, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨9043, 19200⟩, tR := ⟨13011, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13011, 25600⟩, tR := ⟨20947, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20947, 38400⟩, tR := ⟨8951, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8951, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS03G1 : SupportHGroupSpec :=
  { hLo := ⟨17909, 25000⟩
    hHi := ⟨42909, 50000⟩
    subcells := [supTailN10To14AS03G1B0] }

def supTailN10To14AS03G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨10267, 20000⟩
    sWit := ⟨8191, 10000⟩
    tWit := ⟨8191, 10000⟩
    c := ⟨39, 20⟩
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
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨201, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨33311, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨33311, 76800⟩, tR := ⟨9043, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨9043, 19200⟩, tR := ⟨13011, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13011, 25600⟩, tR := ⟨20947, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20947, 38400⟩, tR := ⟨8951, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8951, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS03G2 : SupportHGroupSpec :=
  { hLo := ⟨42909, 50000⟩
    hHi := ⟨92909, 100000⟩
    subcells := [supTailN10To14AS03G2B0] }

def supTailN10To14AS03G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18493, 50000⟩
    sWit := ⟨1907, 2500⟩
    tWit := ⟨1907, 2500⟩
    c := ⟨77, 40⟩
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
      { tL := ⟨631, 5120⟩, tR := ⟨1853, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1753, 6400⟩, tR := ⟨7563, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7563, 25600⟩, tR := ⟨4057, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4057, 12800⟩, tR := ⟨1733, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1733, 5120⟩, tR := ⟨9, 25⟩, mode := (.geom (.coord .cos .cosAdd .right) .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨103, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨3567, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3567, 8000⟩, tR := ⟨15661, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15661, 32000⟩, tR := ⟨8527, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8527, 16000⟩, tR := ⟨18447, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18447, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS03G3 : SupportHGroupSpec :=
  { hLo := ⟨92909, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS03G3B0] }

def supTailN10To14AStrip03 : SupportStripSpec :=
  { rhoLo := ⟨693, 320⟩
    rhoHi := ⟨1479, 640⟩
    R := ⟨2279, 320⟩
    bRhoHiLo := ⟨83844883, 125000000⟩
    bRhoHiHi := ⟨134151813, 200000000⟩
    bRhoLoHi := ⟨10911469, 15625000⟩
    sRhoLo := ⟨3562293, 1000000⟩
    hGroups := [supTailN10To14AS03G0, supTailN10To14AS03G1, supTailN10To14AS03G2, supTailN10To14AS03G3] }

def supTailN10To14AS04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8533, 10000⟩
    sWit := ⟨10677, 10000⟩
    tWit := ⟨10677, 10000⟩
    c := ⟨39, 20⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨147, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨876061977, 274877906944⟩)) },
      { tL := ⟨147, 2560⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨195, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨195, 512⟩, tR := ⟨32311, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨32311, 76800⟩, tR := ⟨8843, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8843, 19200⟩, tR := ⟨12811, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12811, 25600⟩, tR := ⟨20747, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20747, 38400⟩, tR := ⟨8911, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8911, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨83, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨83, 128⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨333, 512⟩, tR := ⟨167, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨167, 256⟩, tR := ⟨6367, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6367, 9216⟩, tR := ⟨3361, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3361, 4608⟩, tR := ⟨2359, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2359, 3072⟩, tR := ⟨929, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨929, 1152⟩, tR := ⟨7787, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7787, 9216⟩, tR := ⟨1357, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1357, 1536⟩, tR := ⟨8497, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8497, 9216⟩, tR := ⟨2213, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2213, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS04G0 : SupportHGroupSpec :=
  { hLo := ⟨5089, 12500⟩
    hHi := ⟨17589, 25000⟩
    subcells := [supTailN10To14AS04G0B0] }

def supTailN10To14AS04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨8883, 12500⟩
    sWit := ⟨8743, 10000⟩
    tWit := ⟨8743, 10000⟩
    c := ⟨37, 20⟩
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
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨103, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨16843, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16843, 38400⟩, tR := ⟨4559, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4559, 9600⟩, tR := ⟨6543, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6543, 12800⟩, tR := ⟨10511, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10511, 19200⟩, tR := ⟨4483, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4483, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS04G1 : SupportHGroupSpec :=
  { hLo := ⟨17589, 25000⟩
    hHi := ⟨42589, 50000⟩
    subcells := [supTailN10To14AS04G1B0] }

def supTailN10To14AS04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨5239, 10000⟩
    sWit := ⟨3713, 5000⟩
    tWit := ⟨3713, 5000⟩
    c := ⟨73, 40⟩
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
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1949, 12800⟩, tR := ⟨4481, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4481, 25600⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨6813, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7979, 25600⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨103, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨707, 1600⟩, smooth := some (.line, .exact) },
      { tL := ⟨707, 1600⟩, tR := ⟨191, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 400⟩, tR := ⟨821, 1600⟩, smooth := some (.line, .exact) },
      { tL := ⟨821, 1600⟩, tR := ⟨439, 800⟩, smooth := some (.line, .exact) },
      { tL := ⟨439, 800⟩, tR := ⟨187, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨187, 320⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS04G2 : SupportHGroupSpec :=
  { hLo := ⟨42589, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS04G2B0] }

def supTailN10To14AStrip04 : SupportStripSpec :=
  { rhoLo := ⟨1479, 640⟩
    rhoHi := ⟨393, 160⟩
    R := ⟨593, 80⟩
    bRhoHiLo := ⟨644918249, 1000000000⟩
    bRhoHiHi := ⟨2579673, 4000000⟩
    bRhoLoHi := ⟨134151813, 200000000⟩
    sRhoLo := ⟨730491, 200000⟩
    hGroups := [supTailN10To14AS04G0, supTailN10To14AS04G1, supTailN10To14AS04G2] }

def supTailN10To14AS05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨89487, 100000⟩
    sWit := ⟨5337, 5000⟩
    tWit := ⟨5337, 5000⟩
    c := ⟨37, 20⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨751, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨4281310651, 1099511627776⟩)) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨16343, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16343, 38400⟩, tR := ⟨4459, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4459, 9600⟩, tR := ⟨6443, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6443, 12800⟩, tR := ⟨10411, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10411, 19200⟩, tR := ⟨4463, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4463, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨335, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨335, 512⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS05G0 : SupportHGroupSpec :=
  { hLo := ⟨19219, 50000⟩
    hHi := ⟨69219, 100000⟩
    subcells := [supTailN10To14AS05G0B0] }

def supTailN10To14AS05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨18043, 25000⟩
    sWit := ⟨4339, 5000⟩
    tWit := ⟨4339, 5000⟩
    c := ⟨71, 40⟩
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
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨103, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨16843, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16843, 38400⟩, tR := ⟨4559, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4559, 9600⟩, tR := ⟨6543, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6543, 12800⟩, tR := ⟨10511, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10511, 19200⟩, tR := ⟨4483, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4483, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨6431, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6431, 9216⟩, tR := ⟨3389, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3389, 4608⟩, tR := ⟨2375, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2375, 3072⟩, tR := ⟨467, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨467, 576⟩, tR := ⟨7819, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 9216⟩, tR := ⟨1361, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1361, 1536⟩, tR := ⟨8513, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8513, 9216⟩, tR := ⟨2215, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2215, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS05G1 : SupportHGroupSpec :=
  { hLo := ⟨69219, 100000⟩
    hHi := ⟨169219, 200000⟩
    subcells := [supTailN10To14AS05G1B0] }

def supTailN10To14AS05G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6663, 12500⟩
    sWit := ⟨183, 250⟩
    tWit := ⟨183, 250⟩
    c := ⟨7, 4⟩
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
      { tL := ⟨1949, 12800⟩, tR := ⟨633, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS05G2 : SupportHGroupSpec :=
  { hLo := ⟨169219, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS05G2B0] }

def supTailN10To14AStrip05 : SupportStripSpec :=
  { rhoLo := ⟨393, 160⟩
    rhoHi := ⟨333, 128⟩
    R := ⟨493, 64⟩
    bRhoHiLo := ⟨31034241, 50000000⟩
    bRhoHiHi := ⟨620684821, 1000000000⟩
    bRhoLoHi := ⟨2579673, 4000000⟩
    sRhoLo := ⟨1873043, 500000⟩
    hGroups := [supTailN10To14AS05G0, supTailN10To14AS05G1, supTailN10To14AS05G2] }

def supTailN10To14AS06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨46569, 50000⟩
    sWit := ⟨3517, 5000⟩
    tWit := ⟨3517, 5000⟩
    c := ⟨33, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1383, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1383, 51200⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨2549, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2549, 51200⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨743, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨743, 10240⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨4881, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4881, 51200⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨663, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨4481, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4481, 25600⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨5647, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5647, 25600⟩, tR := ⟨11877, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11877, 51200⟩, tR := ⟨623, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 2560⟩, tR := ⟨13043, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨13043, 51200⟩, tR := ⟨6813, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6813, 25600⟩, tR := ⟨14209, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨14209, 51200⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1849, 6400⟩, tR := ⟨615, 2048⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨615, 2048⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7979, 25600⟩, tR := ⟨16541, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨16541, 51200⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨17707, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨17707, 51200⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨18873, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18873, 51200⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨107, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨107, 256⟩, tR := ⟨28043, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨28043, 64000⟩, tR := ⟨3667, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3667, 8000⟩, tR := ⟨30629, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30629, 64000⟩, tR := ⟨15961, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15961, 32000⟩, tR := ⟨8627, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8627, 16000⟩, tR := ⟨18547, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18547, 32000⟩, tR := ⟨38387, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨38387, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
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

def supTailN10To14AS06G0 : SupportHGroupSpec :=
  { hLo := ⟨7281, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS06G0B0] }

def supTailN10To14AStrip06 : SupportStripSpec :=
  { rhoLo := ⟨333, 128⟩
    rhoHi := ⟨879, 320⟩
    R := ⟨1279, 160⟩
    bRhoHiLo := ⟨298970167, 500000000⟩
    bRhoHiHi := ⟨119588067, 200000000⟩
    bRhoLoHi := ⟨620684821, 1000000000⟩
    sRhoLo := ⟨960733, 250000⟩
    hGroups := [supTailN10To14AS06G0] }

def supTailN10To14AS07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨47213, 50000⟩
    sWit := ⟨10709, 10000⟩
    tWit := ⟨10709, 10000⟩
    c := ⟨33, 20⟩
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
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨10937, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10937, 25600⟩, tR := ⟨2981, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2981, 6400⟩, tR := ⟨12911, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12911, 25600⟩, tR := ⟨6949, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6949, 12800⟩, tR := ⟨2977, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2977, 5120⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS07G0 : SupportHGroupSpec :=
  { hLo := ⟨32921, 100000⟩
    hHi := ⟨132921, 200000⟩
    subcells := [supTailN10To14AS07G0B0] }

def supTailN10To14AS07G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨467, 625⟩
    sWit := ⟨1701, 2000⟩
    tWit := ⟨1701, 2000⟩
    c := ⟨63, 40⟩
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
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS07G1 : SupportHGroupSpec :=
  { hLo := ⟨132921, 200000⟩
    hHi := ⟨332921, 400000⟩
    subcells := [supTailN10To14AS07G1B0] }

def supTailN10To14AS07G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨55433, 100000⟩
    sWit := ⟨7763, 10000⟩
    tWit := ⟨7763, 10000⟩
    c := ⟨63, 40⟩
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
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN10To14AS07G2 : SupportHGroupSpec :=
  { hLo := ⟨332921, 400000⟩
    hHi := ⟨732921, 800000⟩
    subcells := [supTailN10To14AS07G2B0] }

def supTailN10To14AS07G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨10021, 25000⟩
    sWit := ⟨3561, 5000⟩
    tWit := ⟨3561, 5000⟩
    c := ⟨31, 20⟩
    tau := ⟨19, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1383, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1383, 51200⟩, tR := ⟨983, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨983, 25600⟩, tR := ⟨2549, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2549, 51200⟩, tR := ⟨783, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨783, 12800⟩, tR := ⟨2149, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2149, 25600⟩, tR := ⟨683, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨683, 6400⟩, tR := ⟨663, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨663, 5120⟩, tR := ⟨1949, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1949, 12800⟩, tR := ⟨4481, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4481, 25600⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨5647, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5647, 25600⟩, tR := ⟨623, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨623, 2560⟩, tR := ⟨6813, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7979, 25600⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨18873, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨18873, 51200⟩, tR := ⟨19, 50⟩, mode := (.twoCorner .exact .poly6 .cosAdd) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨1821, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1821, 4000⟩, tR := ⟨7943, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7943, 16000⟩, tR := ⟨4301, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4301, 8000⟩, tR := ⟨9261, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9261, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨85, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨2165, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2165, 3072⟩, tR := ⟨1139, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1139, 1536⟩, tR := ⟨797, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨797, 1024⟩, tR := ⟨313, 384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨313, 384⟩, tR := ⟨2617, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2617, 3072⟩, tR := ⟨455, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨455, 512⟩, tR := ⟨2843, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3072⟩, tR := ⟨739, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨739, 768⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS07G3 : SupportHGroupSpec :=
  { hLo := ⟨732921, 800000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS07G3B0] }

def supTailN10To14AStrip07 : SupportStripSpec :=
  { rhoLo := ⟨879, 320⟩
    rhoHi := ⟨243, 80⟩
    R := ⟨343, 40⟩
    bRhoHiLo := ⟨278242651, 500000000⟩
    bRhoHiHi := ⟨556485303, 1000000000⟩
    bRhoLoHi := ⟨119588067, 200000000⟩
    sRhoLo := ⟨788551, 200000⟩
    hGroups := [supTailN10To14AS07G0, supTailN10To14AS07G1, supTailN10To14AS07G2, supTailN10To14AS07G3] }

def supTailN10To14AS08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4769, 5000⟩
    sWit := ⟨2683, 2500⟩
    tWit := ⟨2683, 2500⟩
    c := ⟨61, 40⟩
    tau := ⟨9, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨751, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨751, 12800⟩, tR := ⟨651, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨651, 6400⟩, tR := ⟨1853, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨5531, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5531, 12800⟩, tR := ⟨1503, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1503, 3200⟩, tR := ⟨6493, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6493, 12800⟩, tR := ⟨3487, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3487, 6400⟩, tR := ⟨1491, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1491, 2560⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨5769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5769, 8192⟩, tR := ⟨3057, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3057, 4096⟩, tR := ⟨6459, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6459, 8192⟩, tR := ⟨1701, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1701, 2048⟩, tR := ⟨7149, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7149, 8192⟩, tR := ⟨3747, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3747, 4096⟩, tR := ⟨7839, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7839, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS08G0 : SupportHGroupSpec :=
  { hLo := ⟨15023, 50000⟩
    hHi := ⟨65023, 100000⟩
    subcells := [supTailN10To14AS08G0B0] }

def supTailN10To14AS08G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨37987, 50000⟩
    sWit := ⟨2101, 2500⟩
    tWit := ⟨2101, 2500⟩
    c := ⟨59, 40⟩
    tau := ⟨37, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨767, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨767, 12800⟩, tR := ⟨667, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨667, 6400⟩, tR := ⟨1901, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨7209, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7209, 16000⟩, tR := ⟨31547, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31547, 64000⟩, tR := ⟨17129, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17129, 32000⟩, tR := ⟨36969, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36969, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨2149, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2149, 3072⟩, tR := ⟨283, 384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨283, 384⟩, tR := ⟨793, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨793, 1024⟩, tR := ⟨1247, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1247, 1536⟩, tR := ⟨2609, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2609, 3072⟩, tR := ⟨227, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨227, 256⟩, tR := ⟨2839, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2839, 3072⟩, tR := ⟨1477, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1477, 1536⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS08G1 : SupportHGroupSpec :=
  { hLo := ⟨65023, 100000⟩
    hHi := ⟨165023, 200000⟩
    subcells := [supTailN10To14AS08G1B0] }

def supTailN10To14AS08G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨56497, 100000⟩
    sWit := ⟨3453, 5000⟩
    tWit := ⟨3453, 5000⟩
    c := ⟨29, 20⟩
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
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨1821, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1821, 4000⟩, tR := ⟨7943, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7943, 16000⟩, tR := ⟨4301, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4301, 8000⟩, tR := ⟨9261, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9261, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨21, 32⟩, smooth := some (.line, .upper) },
      { tL := ⟨21, 32⟩, tR := ⟨337, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨337, 512⟩, tR := ⟨169, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨6431, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6431, 9216⟩, tR := ⟨3389, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3389, 4608⟩, tR := ⟨2375, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2375, 3072⟩, tR := ⟨467, 576⟩, smooth := some (.curve, .upper) },
      { tL := ⟨467, 576⟩, tR := ⟨7819, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 9216⟩, tR := ⟨1361, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1361, 1536⟩, tR := ⟨8513, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8513, 9216⟩, tR := ⟨2215, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2215, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS08G2 : SupportHGroupSpec :=
  { hLo := ⟨165023, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS08G2B0] }

def supTailN10To14AStrip08 : SupportStripSpec :=
  { rhoLo := ⟨243, 80⟩
    rhoHi := ⟨213, 64⟩
    R := ⟨293, 32⟩
    bRhoHiLo := ⟨129941333, 250000000⟩
    bRhoHiHi := ⟨519765333, 1000000000⟩
    bRhoLoHi := ⟨556485303, 1000000000⟩
    sRhoLo := ⟨415047, 100000⟩
    hGroups := [supTailN10To14AS08G0, supTailN10To14AS08G1, supTailN10To14AS08G2] }

def supTailN10To14AS09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨96107, 100000⟩
    sWit := ⟨3319, 5000⟩
    tWit := ⟨3319, 5000⟩
    c := ⟨13, 10⟩
    tau := ⟨41, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1031, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1031, 25600⟩, tR := ⟨831, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨831, 12800⟩, tR := ⟨731, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨731, 6400⟩, tR := ⟨2093, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2093, 12800⟩, tR := ⟨681, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨681, 3200⟩, tR := ⟨671, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 2560⟩, tR := ⟨1993, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1993, 6400⟩, tR := ⟨4617, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4617, 12800⟩, tR := ⟨41, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨41, 100⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7559, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7559, 16000⟩, tR := ⟨32597, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32597, 64000⟩, tR := ⟨17479, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17479, 32000⟩, tR := ⟨37319, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37319, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨85, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨2165, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2165, 3072⟩, tR := ⟨1139, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1139, 1536⟩, tR := ⟨797, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨797, 1024⟩, tR := ⟨313, 384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨313, 384⟩, tR := ⟨2617, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2617, 3072⟩, tR := ⟨455, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨455, 512⟩, tR := ⟨2843, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2843, 3072⟩, tR := ⟨739, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨739, 768⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS09G0 : SupportHGroupSpec :=
  { hLo := ⟨27633, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS09G0B0] }

def supTailN10To14AStrip09 : SupportStripSpec :=
  { rhoLo := ⟨213, 64⟩
    rhoHi := ⟨579, 160⟩
    R := ⟨779, 80⟩
    bRhoHiLo := ⟨48710881, 100000000⟩
    bRhoHiHi := ⟨487108811, 1000000000⟩
    bRhoLoHi := ⟨519765333, 1000000000⟩
    sRhoLo := ⟨873531, 200000⟩
    hGroups := [supTailN10To14AS09G0] }

def supTailN10To14AS10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨777, 800⟩
    sWit := ⟨10749, 10000⟩
    tWit := ⟨10749, 10000⟩
    c := ⟨49, 40⟩
    tau := ⟨2, 5⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨163, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨163, 2560⟩, tR := ⟨143, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨143, 1280⟩, tR := ⟨409, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨409, 2560⟩, tR := ⟨133, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨133, 640⟩, tR := ⟨131, 512⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨131, 512⟩, tR := ⟨389, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨389, 1280⟩, tR := ⟨901, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨901, 2560⟩, tR := ⟨2, 5⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨2, 5⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨11437, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨11437, 25600⟩, tR := ⟨3081, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3081, 6400⟩, tR := ⟨13211, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13211, 25600⟩, tR := ⟨7049, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7049, 12800⟩, tR := ⟨2997, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2997, 5120⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨173, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨347, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨2197, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2197, 3072⟩, tR := ⟨1153, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1153, 1536⟩, tR := ⟨805, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨805, 1024⟩, tR := ⟨631, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨631, 768⟩, tR := ⟨2633, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2633, 3072⟩, tR := ⟨457, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨457, 512⟩, tR := ⟨2851, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2851, 3072⟩, tR := ⟨185, 192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨185, 192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS10G0 : SupportHGroupSpec :=
  { hLo := ⟨23809, 100000⟩
    hHi := ⟨123809, 200000⟩
    subcells := [supTailN10To14AS10G0B0] }

def supTailN10To14AS10G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9817, 12500⟩
    sWit := ⟨4077, 5000⟩
    tWit := ⟨4077, 5000⟩
    c := ⟨6, 5⟩
    tau := ⟨41, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1031, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1031, 25600⟩, tR := ⟨831, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨831, 12800⟩, tR := ⟨731, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨731, 6400⟩, tR := ⟨2093, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2093, 12800⟩, tR := ⟨681, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨681, 3200⟩, tR := ⟨671, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 2560⟩, tR := ⟨1993, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1993, 6400⟩, tR := ⟨4617, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4617, 12800⟩, tR := ⟨41, 100⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨41, 100⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨107, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨107, 256⟩, tR := ⟨215, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨215, 512⟩, tR := ⟨7359, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7359, 16000⟩, tR := ⟨31997, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31997, 64000⟩, tR := ⟨17279, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17279, 32000⟩, tR := ⟨37119, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37119, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨6559, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6559, 9216⟩, tR := ⟨3445, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 4608⟩, tR := ⟨2407, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2407, 3072⟩, tR := ⟨59, 72⟩, smooth := some (.curve, .upper) },
      { tL := ⟨59, 72⟩, tR := ⟨7883, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7883, 9216⟩, tR := ⟨1369, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1369, 1536⟩, tR := ⟨8545, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8545, 9216⟩, tR := ⟨2219, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2219, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS10G1 : SupportHGroupSpec :=
  { hLo := ⟨123809, 200000⟩
    hHi := ⟨323809, 400000⟩
    subcells := [supTailN10To14AS10G1B0] }

def supTailN10To14AS10G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨58709, 100000⟩
    sWit := ⟨6573, 10000⟩
    tWit := ⟨6573, 10000⟩
    c := ⟨47, 40⟩
    tau := ⟨21, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1047, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1047, 25600⟩, tR := ⟨847, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨847, 12800⟩, tR := ⟨2341, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2341, 25600⟩, tR := ⟨747, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨747, 6400⟩, tR := ⟨2141, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2141, 12800⟩, tR := ⟨697, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨21, 50⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨1871, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1871, 4000⟩, tR := ⟨8093, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8093, 16000⟩, tR := ⟨4351, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4351, 8000⟩, tR := ⟨9311, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9311, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨6559, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6559, 9216⟩, tR := ⟨3445, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3445, 4608⟩, tR := ⟨2407, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2407, 3072⟩, tR := ⟨59, 72⟩, smooth := some (.curve, .upper) },
      { tL := ⟨59, 72⟩, tR := ⟨7883, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7883, 9216⟩, tR := ⟨1369, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1369, 1536⟩, tR := ⟨8545, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8545, 9216⟩, tR := ⟨2219, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2219, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14AS10G2 : SupportHGroupSpec :=
  { hLo := ⟨323809, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14AS10G2B0] }

def supTailN10To14AStrip10 : SupportStripSpec :=
  { rhoLo := ⟨579, 160⟩
    rhoHi := ⟨21, 5⟩
    R := ⟨109, 10⟩
    bRhoHiLo := ⟨21589889, 50000000⟩
    bRhoHiHi := ⟨431797781, 1000000000⟩
    bRhoLoHi := ⟨487108811, 1000000000⟩
    sRhoLo := ⟨4592967, 1000000⟩
    hGroups := [supTailN10To14AS10G0, supTailN10To14AS10G1, supTailN10To14AS10G2] }

def supTailN10To14ACover : SupportCoverSpec :=
  { ns := [10, 11, 12, 13, 14]
    rhoStart := ⟨15, 8⟩
    rhoEnd := ⟨21, 5⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN10To14AStrip00, supTailN10To14AStrip01, supTailN10To14AStrip02, supTailN10To14AStrip03, supTailN10To14AStrip04, supTailN10To14AStrip05, supTailN10To14AStrip06, supTailN10To14AStrip07, supTailN10To14AStrip08, supTailN10To14AStrip09, supTailN10To14AStrip10] }

end BerryEsseen
