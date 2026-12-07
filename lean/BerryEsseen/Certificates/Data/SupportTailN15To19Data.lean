module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN15To19S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1787, 2500⟩
    sWit := ⟨5323, 5000⟩
    tWit := ⟨5323, 5000⟩
    c := ⟨9, 4⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨639, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨336846065, 274877906944⟩)) },
      { tL := ⟨639, 12800⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨1517, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1517, 12800⟩, tR := ⟨489, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨489, 3200⟩, tR := ⟨479, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨479, 2560⟩, tR := ⟨1417, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1417, 6400⟩, tR := ⟨3273, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨8437, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8437, 25600⟩, tR := ⟨189, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨189, 512⟩, tR := ⟨95, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨31811, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨31811, 76800⟩, tR := ⟨8743, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8743, 19200⟩, tR := ⟨12711, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12711, 25600⟩, tR := ⟨20647, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20647, 38400⟩, tR := ⟨8891, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8891, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S00G0 : SupportHGroupSpec :=
  { hLo := ⟨49459, 100000⟩
    hHi := ⟨149459, 200000⟩
    subcells := [supTailN15To19S00G0B0] }

def supTailN15To19S00G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨1329, 2000⟩
    sWit := ⟨2239, 2500⟩
    tWit := ⟨2239, 2500⟩
    c := ⟨43, 20⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨171, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨171, 5120⟩, tR := ⟨131, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨131, 2560⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨313, 2560⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨293, 1280⟩, tR := ⟨677, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨879, 2560⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨879, 2560⟩, tR := ⟨99, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨873, 2000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨873, 2000⟩, tR := ⟨3859, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3859, 8000⟩, tR := ⟨2113, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2113, 4000⟩, tR := ⟨4593, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4593, 8000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S00G1 : SupportHGroupSpec :=
  { hLo := ⟨149459, 200000⟩
    hHi := ⟨349459, 400000⟩
    subcells := [supTailN15To19S00G1B0] }

def supTailN15To19S00G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3041, 6250⟩
    sWit := ⟨3907, 5000⟩
    tWit := ⟨3907, 5000⟩
    c := ⟨21, 10⟩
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
      { tL := ⟨571, 6400⟩, tR := ⟨551, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨9043, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨9043, 25600⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S00G2 : SupportHGroupSpec :=
  { hLo := ⟨349459, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S00G2B0] }

def supTailN15To19Strip00 : SupportStripSpec :=
  { rhoLo := ⟨19, 10⟩
    rhoHi := ⟨647, 320⟩
    R := ⟨1047, 160⟩
    bRhoHiLo := ⟨363725507, 500000000⟩
    bRhoHiHi := ⟨145490203, 200000000⟩
    bRhoLoHi := ⟨94209063, 125000000⟩
    sRhoLo := ⟨681469, 200000⟩
    hGroups := [supTailN15To19S00G0, supTailN15To19S00G1, supTailN15To19S00G2] }

def supTailN15To19S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨75623, 100000⟩
    sWit := ⟨10663, 10000⟩
    tWit := ⟨10663, 10000⟩
    c := ⟨87, 40⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨639, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 (.const ⟨844250995, 549755813888⟩)) },
      { tL := ⟨639, 12800⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨1517, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1517, 12800⟩, tR := ⟨489, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨489, 3200⟩, tR := ⟨479, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨479, 2560⟩, tR := ⟨1417, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1417, 6400⟩, tR := ⟨3273, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨8437, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8437, 25600⟩, tR := ⟨189, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨189, 512⟩, tR := ⟨95, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨95, 256⟩, tR := ⟨191, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨191, 512⟩, tR := ⟨31811, 76800⟩, smooth := some (.line, .exact) },
      { tL := ⟨31811, 76800⟩, tR := ⟨8743, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨8743, 19200⟩, tR := ⟨12711, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12711, 25600⟩, tR := ⟨20647, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨20647, 38400⟩, tR := ⟨8891, 15360⟩, smooth := some (.line, .exact) },
      { tL := ⟨8891, 15360⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S01G0 : SupportHGroupSpec :=
  { hLo := ⟨46647, 100000⟩
    hHi := ⟨146647, 200000⟩
    subcells := [supTailN15To19S01G0B0] }

def supTailN15To19S01G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨33999, 50000⟩
    sWit := ⟨2223, 2500⟩
    tWit := ⟨2223, 2500⟩
    c := ⟨83, 40⟩
    tau := ⟨31, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨871, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨871, 25600⟩, tR := ⟨671, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨671, 12800⟩, tR := ⟨571, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨571, 6400⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4459, 12800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4459, 12800⟩, tR := ⟨99, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨25, 64⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨873, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨873, 2000⟩, tR := ⟨3859, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3859, 8000⟩, tR := ⟨2113, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2113, 4000⟩, tR := ⟨4593, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4593, 8000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6359, 8192⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1681, 2048⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7089, 8192⟩, tR := ⟨3727, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3727, 4096⟩, tR := ⟨7819, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7819, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S01G1 : SupportHGroupSpec :=
  { hLo := ⟨146647, 200000⟩
    hHi := ⟨346647, 400000⟩
    subcells := [supTailN15To19S01G1B0] }

def supTailN15To19S01G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24949, 50000⟩
    sWit := ⟨1923, 2500⟩
    tWit := ⟨1923, 2500⟩
    c := ⟨81, 40⟩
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
      { tL := ⟨571, 6400⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨9043, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨9043, 25600⟩, tR := ⟨203, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S01G2 : SupportHGroupSpec :=
  { hLo := ⟨346647, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S01G2B0] }

def supTailN15To19Strip01 : SupportStripSpec :=
  { rhoLo := ⟨647, 320⟩
    rhoHi := ⟨343, 160⟩
    R := ⟨543, 80⟩
    bRhoHiLo := ⟨70264353, 100000000⟩
    bRhoHiHi := ⟨702643531, 1000000000⟩
    bRhoLoHi := ⟨145490203, 200000000⟩
    sRhoLo := ⟨3476777, 1000000⟩
    hGroups := [supTailN15To19S01G0, supTailN15To19S01G1, supTailN15To19S01G2] }

def supTailN15To19S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨89733, 100000⟩
    sWit := ⟨3677, 5000⟩
    tWit := ⟨3677, 5000⟩
    c := ⟨19, 10⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1287, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1287, 51200⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨2261, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2261, 51200⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨647, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨647, 10240⟩, tR := ⟨1861, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1861, 25600⟩, tR := ⟨4209, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4209, 51200⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨5183, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5183, 51200⟩, tR := ⟨567, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨567, 5120⟩, tR := ⟨6157, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6157, 51200⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨7131, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨7131, 51200⟩, tR := ⟨3809, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3809, 25600⟩, tR := ⟨1621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1621, 10240⟩, tR := ⟨537, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨537, 3200⟩, tR := ⟨9079, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9079, 51200⟩, tR := ⟨4783, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4783, 25600⟩, tR := ⟨10053, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10053, 51200⟩, tR := ⟨527, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨527, 2560⟩, tR := ⟨11027, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨11027, 51200⟩, tR := ⟨5757, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5757, 25600⟩, tR := ⟨12001, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12001, 51200⟩, tR := ⟨1561, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1561, 6400⟩, tR := ⟨519, 2048⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨519, 2048⟩, tR := ⟨6731, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6731, 25600⟩, tR := ⟨13949, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨13949, 51200⟩, tR := ⟨3609, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3609, 12800⟩, tR := ⟨14923, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨14923, 51200⟩, tR := ⟨1541, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1541, 5120⟩, tR := ⟨8, 25⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨17513, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨17513, 51200⟩, tR := ⟨9321, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨9321, 25600⟩, tR := ⟨19771, 51200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨19771, 51200⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨55411, 128000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨55411, 128000⟩, tR := ⟨7259, 16000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨7259, 16000⟩, tR := ⟨60733, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨60733, 128000⟩, tR := ⟨31697, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31697, 64000⟩, tR := ⟨13211, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13211, 25600⟩, tR := ⟨17179, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17179, 32000⟩, tR := ⟨71377, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨71377, 128000⟩, tR := ⟨37019, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37019, 64000⟩, tR := ⟨76699, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨76699, 128000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨331, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨331, 512⟩, tR := ⟨5657, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5657, 8192⟩, tR := ⟨3009, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3009, 4096⟩, tR := ⟨12397, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12397, 16384⟩, tR := ⟨6379, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6379, 8192⟩, tR := ⟨13119, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13119, 16384⟩, tR := ⟨1685, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1685, 2048⟩, tR := ⟨13841, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13841, 16384⟩, tR := ⟨7101, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7101, 8192⟩, tR := ⟨14563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14563, 16384⟩, tR := ⟨3731, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3731, 4096⟩, tR := ⟨15285, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15285, 16384⟩, tR := ⟨7823, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7823, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S02G0 : SupportHGroupSpec :=
  { hLo := ⟨44137, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S02G0B0] }

def supTailN15To19Strip02 : SupportStripSpec :=
  { rhoLo := ⟨343, 160⟩
    rhoHi := ⟨145, 64⟩
    R := ⟨225, 32⟩
    bRhoHiLo := ⟨679165469, 1000000000⟩
    bRhoHiHi := ⟨67916547, 100000000⟩
    bRhoLoHi := ⟨702643531, 1000000000⟩
    sRhoLo := ⟨3549037, 1000000⟩
    hGroups := [supTailN15To19S02G0] }

def supTailN15To19S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨90807, 100000⟩
    sWit := ⟨7263, 10000⟩
    tWit := ⟨7263, 10000⟩
    c := ⟨73, 40⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨2309, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2309, 51200⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1709, 12800⟩, tR := ⟨3921, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3921, 25600⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨4927, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4927, 25600⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨12369, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12369, 51200⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6939, 25600⟩, tR := ⟨14381, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨14381, 51200⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3721, 12800⟩, tR := ⟨15387, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨15387, 51200⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨8961, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8961, 25600⟩, tR := ⟨4737, 12800⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4737, 12800⟩, tR := ⟨9987, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨9987, 25600⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨53, 128⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨53, 128⟩, tR := ⟨1821, 4000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨1821, 4000⟩, tR := ⟨7943, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7943, 16000⟩, tR := ⟨4301, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4301, 8000⟩, tR := ⟨9261, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9261, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S03G0 : SupportHGroupSpec :=
  { hLo := ⟨10471, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S03G0B0] }

def supTailN15To19Strip03 : SupportStripSpec :=
  { rhoLo := ⟨145, 64⟩
    rhoHi := ⟨191, 80⟩
    R := ⟨291, 40⟩
    bRhoHiLo := ⟨131387221, 200000000⟩
    bRhoHiHi := ⟨328468053, 500000000⟩
    bRhoLoHi := ⟨67916547, 100000000⟩
    sRhoLo := ⟨724791, 200000⟩
    hGroups := [supTailN15To19S03G0] }

def supTailN15To19S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨11289, 12500⟩
    sWit := ⟨10673, 10000⟩
    tWit := ⟨10673, 10000⟩
    c := ⟨15, 8⟩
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
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨137, 400⟩, smooth := some (.line, .exact) },
      { tL := ⟨137, 400⟩, tR := ⟨3, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨3, 8⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨16093, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16093, 38400⟩, tR := ⟨4409, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4409, 9600⟩, tR := ⟨6393, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6393, 12800⟩, tR := ⟨10361, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10361, 19200⟩, tR := ⟨4453, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4453, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S04G0 : SupportHGroupSpec :=
  { hLo := ⟨9501, 25000⟩
    hHi := ⟨34501, 50000⟩
    subcells := [supTailN15To19S04G0B0] }

def supTailN15To19S04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3619, 5000⟩
    sWit := ⟨4333, 5000⟩
    tWit := ⟨4333, 5000⟩
    c := ⟨71, 40⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨1303, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1303, 51200⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨903, 25600⟩, tR := ⟨2309, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2309, 51200⟩, tR := ⟨703, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨703, 12800⟩, tR := ⟨1909, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1909, 25600⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨583, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨583, 5120⟩, tR := ⟨1709, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1709, 12800⟩, tR := ⟨3921, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3921, 25600⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨4927, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4927, 25600⟩, tR := ⟨543, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨543, 2560⟩, tR := ⟨5933, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5933, 25600⟩, tR := ⟨12369, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨12369, 51200⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6939, 25600⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3721, 12800⟩, tR := ⟨15387, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨15387, 51200⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨9299, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9299, 25600⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨54061, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨54061, 128000⟩, tR := ⟨7109, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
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

def supTailN15To19S04G1 : SupportHGroupSpec :=
  { hLo := ⟨34501, 50000⟩
    hHi := ⟨84501, 100000⟩
    subcells := [supTailN15To19S04G1B0] }

def supTailN15To19S04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨13369, 25000⟩
    sWit := ⟨3991, 5000⟩
    tWit := ⟨3991, 5000⟩
    c := ⟨9, 5⟩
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
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6939, 25600⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3721, 12800⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨1153, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1153, 3200⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨3517, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3517, 8000⟩, tR := ⟨15511, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15511, 32000⟩, tR := ⟨8477, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8477, 16000⟩, tR := ⟨18397, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18397, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S04G2 : SupportHGroupSpec :=
  { hLo := ⟨84501, 100000⟩
    hHi := ⟨184501, 200000⟩
    subcells := [supTailN15To19S04G2B0] }

def supTailN15To19S04G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨38599, 100000⟩
    sWit := ⟨7711, 10000⟩
    tWit := ⟨7711, 10000⟩
    c := ⟨9, 5⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨903, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6939, 25600⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨1153, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1153, 3200⟩, tR := ⟨25, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨25, 64⟩, tR := ⟨201, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨201, 512⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨3517, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3517, 8000⟩, tR := ⟨15511, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15511, 32000⟩, tR := ⟨8477, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8477, 16000⟩, tR := ⟨18397, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18397, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨165, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨165, 256⟩, tR := ⟨5643, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5643, 8192⟩, tR := ⟨3003, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3003, 4096⟩, tR := ⟨6369, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6369, 8192⟩, tR := ⟨1683, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1683, 2048⟩, tR := ⟨7095, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7095, 8192⟩, tR := ⟨3729, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3729, 4096⟩, tR := ⟨7821, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7821, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S04G3 : SupportHGroupSpec :=
  { hLo := ⟨184501, 200000⟩
    hHi := ⟨384501, 400000⟩
    subcells := [supTailN15To19S04G3B0] }

def supTailN15To19S04G4B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨27567, 100000⟩
    sWit := ⟨1859, 2500⟩
    tWit := ⟨1859, 2500⟩
    c := ⟨71, 40⟩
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
      { tL := ⟨5933, 25600⟩, tR := ⟨1609, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1609, 6400⟩, tR := ⟨6939, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6939, 25600⟩, tR := ⟨3721, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3721, 12800⟩, tR := ⟨1589, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1589, 5120⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨9299, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9299, 25600⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S04G4 : SupportHGroupSpec :=
  { hLo := ⟨384501, 400000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S04G4B0] }

def supTailN15To19Strip04 : SupportStripSpec :=
  { rhoLo := ⟨191, 80⟩
    rhoHi := ⟨421, 160⟩
    R := ⟨621, 80⟩
    bRhoHiLo := ⟨61592079, 100000000⟩
    bRhoHiHi := ⟨615920791, 1000000000⟩
    bRhoLoHi := ⟨328468053, 500000000⟩
    sRhoLo := ⟨925343, 250000⟩
    hGroups := [supTailN15To19S04G0, supTailN15To19S04G1, supTailN15To19S04G2, supTailN15To19S04G3, supTailN15To19S04G4] }

def supTailN15To19S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨93757, 100000⟩
    sWit := ⟨10689, 10000⟩
    tWit := ⟨10689, 10000⟩
    c := ⟨69, 40⟩
    tau := ⟨33, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨703, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨703, 12800⟩, tR := ⟨603, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨603, 6400⟩, tR := ⟨1709, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1709, 12800⟩, tR := ⟨553, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨553, 3200⟩, tR := ⟨543, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨543, 2560⟩, tR := ⟨1609, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1609, 6400⟩, tR := ⟨3721, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨16343, 38400⟩, smooth := some (.line, .exact) },
      { tL := ⟨16343, 38400⟩, tR := ⟨4459, 9600⟩, smooth := some (.line, .exact) },
      { tL := ⟨4459, 9600⟩, tR := ⟨6443, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6443, 12800⟩, tR := ⟨10411, 19200⟩, smooth := some (.line, .exact) },
      { tL := ⟨10411, 19200⟩, tR := ⟨4463, 7680⟩, smooth := some (.line, .exact) },
      { tL := ⟨4463, 7680⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S05G0 : SupportHGroupSpec :=
  { hLo := ⟨17391, 50000⟩
    hHi := ⟨67391, 100000⟩
    subcells := [supTailN15To19S05G0B0] }

def supTailN15To19S05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨36941, 50000⟩
    sWit := ⟨8567, 10000⟩
    tWit := ⟨8567, 10000⟩
    c := ⟨67, 40⟩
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
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨101, 256⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨1771, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1771, 4000⟩, tR := ⟨7793, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7793, 16000⟩, tR := ⟨4251, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4251, 8000⟩, tR := ⟨9211, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9211, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S05G1 : SupportHGroupSpec :=
  { hLo := ⟨67391, 100000⟩
    hHi := ⟨167391, 200000⟩
    subcells := [supTailN15To19S05G1B0] }

def supTailN15To19S05G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨6841, 12500⟩
    sWit := ⟨893, 1250⟩
    tWit := ⟨893, 1250⟩
    c := ⟨13, 8⟩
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
      { tL := ⟨401, 5120⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨1043, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1043, 5120⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨2621, 10240⟩, tR := ⟨341, 1280⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨341, 1280⟩, tR := ⟨567, 2048⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨567, 2048⟩, tR := ⟨1471, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1471, 5120⟩, tR := ⟨3049, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3049, 10240⟩, tR := ⟨789, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨789, 2560⟩, tR := ⟨3263, 10240⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3263, 10240⟩, tR := ⟨337, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨337, 1024⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨121, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨121, 320⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨27593, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨27593, 64000⟩, tR := ⟨3617, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3617, 8000⟩, tR := ⟨30279, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30279, 64000⟩, tR := ⟨15811, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15811, 32000⟩, tR := ⟨8577, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8577, 16000⟩, tR := ⟨18497, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18497, 32000⟩, tR := ⟨38337, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨38337, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S05G2 : SupportHGroupSpec :=
  { hLo := ⟨167391, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S05G2B0] }

def supTailN15To19Strip05 : SupportStripSpec :=
  { rhoLo := ⟨421, 160⟩
    rhoHi := ⟨23, 8⟩
    R := ⟨33, 4⟩
    bRhoHiLo := ⟨23161329, 40000000⟩
    bRhoHiHi := ⟨289516613, 500000000⟩
    bRhoLoHi := ⟨615920791, 1000000000⟩
    sRhoLo := ⟨3863091, 1000000⟩
    hGroups := [supTailN15To19S05G0, supTailN15To19S05G1, supTailN15To19S05G2] }

def supTailN15To19S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨94721, 100000⟩
    sWit := ⟨2679, 2500⟩
    tWit := ⟨2679, 2500⟩
    c := ⟨13, 8⟩
    tau := ⟨17, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨719, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨719, 12800⟩, tR := ⟨619, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨619, 6400⟩, tR := ⟨1757, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1757, 12800⟩, tR := ⟨569, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨569, 3200⟩, tR := ⟨559, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨559, 2560⟩, tR := ⟨1657, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1657, 6400⟩, tR := ⟨3833, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3833, 12800⟩, tR := ⟨17, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨17, 50⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨199, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨199, 512⟩, tR := ⟨10937, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10937, 25600⟩, tR := ⟨2981, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨2981, 6400⟩, tR := ⟨12911, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12911, 25600⟩, tR := ⟨6949, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6949, 12800⟩, tR := ⟨2977, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2977, 5120⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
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

def supTailN15To19S06G0 : SupportHGroupSpec :=
  { hLo := ⟨1002, 3125⟩
    hHi := ⟨4127, 6250⟩
    subcells := [supTailN15To19S06G0B0] }

def supTailN15To19S06G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨75099, 100000⟩
    sWit := ⟨2119, 2500⟩
    tWit := ⟨2119, 2500⟩
    c := ⟨63, 40⟩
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
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨203, 512⟩, tR := ⟨51, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨51, 128⟩, tR := ⟨205, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨205, 512⟩, tR := ⟨7109, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7109, 16000⟩, tR := ⟨31247, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31247, 64000⟩, tR := ⟨17029, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17029, 32000⟩, tR := ⟨36869, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36869, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S06G1 : SupportHGroupSpec :=
  { hLo := ⟨4127, 6250⟩
    hHi := ⟨10377, 12500⟩
    subcells := [supTailN15To19S06G1B0] }

def supTailN15To19S06G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨55753, 100000⟩
    sWit := ⟨7009, 10000⟩
    tWit := ⟨7009, 10000⟩
    c := ⟨61, 40⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨591, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨591, 2560⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨211, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨211, 512⟩, tR := ⟨7259, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7259, 16000⟩, tR := ⟨31697, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31697, 64000⟩, tR := ⟨17179, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17179, 32000⟩, tR := ⟨37019, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37019, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S06G2 : SupportHGroupSpec :=
  { hLo := ⟨10377, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S06G2B0] }

def supTailN15To19Strip06 : SupportStripSpec :=
  { rhoLo := ⟨23, 8⟩
    rhoHi := ⟨499, 160⟩
    R := ⟨699, 80⟩
    bRhoHiLo := ⟨545773543, 1000000000⟩
    bRhoHiHi := ⟨68221693, 125000000⟩
    bRhoLoHi := ⟨289516613, 500000000⟩
    sRhoLo := ⟨2016533, 500000⟩
    hGroups := [supTailN15To19S06G0, supTailN15To19S06G1, supTailN15To19S06G2] }

def supTailN15To19S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨23869, 25000⟩
    sWit := ⟨6737, 10000⟩
    tWit := ⟨6737, 10000⟩
    c := ⟨11, 8⟩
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
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1849, 6400⟩, tR := ⟨7979, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨7979, 25600⟩, tR := ⟨4281, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨4281, 12800⟩, tR := ⟨1829, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1829, 5120⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨3767, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3767, 8000⟩, tR := ⟨16261, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16261, 32000⟩, tR := ⟨8727, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8727, 16000⟩, tR := ⟨18647, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18647, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨6511, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6511, 9216⟩, tR := ⟨107, 144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨107, 144⟩, tR := ⟨2395, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2395, 3072⟩, tR := ⟨3761, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3761, 4608⟩, tR := ⟨7859, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7859, 9216⟩, tR := ⟨683, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨683, 768⟩, tR := ⟨8533, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8533, 9216⟩, tR := ⟨4435, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4435, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S07G0 : SupportHGroupSpec :=
  { hLo := ⟨29739, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S07G0B0] }

def supTailN15To19Strip07 : SupportStripSpec :=
  { rhoLo := ⟨499, 160⟩
    rhoHi := ⟨269, 80⟩
    R := ⟨369, 40⟩
    bRhoHiLo := ⟨51570279, 100000000⟩
    bRhoHiHi := ⟨515702791, 1000000000⟩
    bRhoLoHi := ⟨68221693, 125000000⟩
    sRhoLo := ⟨4210297, 1000000⟩
    hGroups := [supTailN15To19S07G0] }

def supTailN15To19S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨96079, 100000⟩
    sWit := ⟨3321, 5000⟩
    tWit := ⟨3321, 5000⟩
    c := ⟨53, 40⟩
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
      { tL := ⟨1901, 12800⟩, tR := ⟨617, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨217, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨217, 512⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨7459, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7459, 16000⟩, tR := ⟨32297, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32297, 64000⟩, tR := ⟨17379, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17379, 32000⟩, tR := ⟨37219, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37219, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S08G0 : SupportHGroupSpec :=
  { hLo := ⟨27729, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S08G0B0] }

def supTailN15To19Strip08 : SupportStripSpec :=
  { rhoLo := ⟨269, 80⟩
    rhoHi := ⟨577, 160⟩
    R := ⟨777, 80⟩
    bRhoHiLo := ⟨244218867, 500000000⟩
    bRhoHiHi := ⟨97687547, 200000000⟩
    bRhoLoHi := ⟨515702791, 1000000000⟩
    sRhoLo := ⟨878781, 200000⟩
    hGroups := [supTailN15To19S08G0] }

def supTailN15To19S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨12071, 12500⟩
    sWit := ⟨3279, 5000⟩
    tWit := ⟨3279, 5000⟩
    c := ⟨5, 4⟩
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
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨7509, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7509, 16000⟩, tR := ⟨32447, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32447, 64000⟩, tR := ⟨17429, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17429, 32000⟩, tR := ⟨37269, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37269, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S09G0 : SupportHGroupSpec :=
  { hLo := ⟨12987, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S09G0B0] }

def supTailN15To19Strip09 : SupportStripSpec :=
  { rhoLo := ⟨577, 160⟩
    rhoHi := ⟨77, 20⟩
    R := ⟨51, 5⟩
    bRhoHiLo := ⟨463645013, 1000000000⟩
    bRhoHiHi := ⟨231822507, 500000000⟩
    bRhoLoHi := ⟨97687547, 200000000⟩
    sRhoLo := ⟨7333, 1600⟩
    hGroups := [supTailN15To19S09G0] }

def supTailN15To19S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97307, 100000⟩
    sWit := ⟨10747, 10000⟩
    tWit := ⟨10747, 10000⟩
    c := ⟨6, 5⟩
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
      { tL := ⟨617, 3200⟩, tR := ⟨607, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨607, 2560⟩, tR := ⟨1801, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1801, 6400⟩, tR := ⟨4169, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨3617, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3617, 8000⟩, tR := ⟨15811, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15811, 32000⟩, tR := ⟨8577, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8577, 16000⟩, tR := ⟨18497, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18497, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN15To19S10G0 : SupportHGroupSpec :=
  { hLo := ⟨11527, 50000⟩
    hHi := ⟨61527, 100000⟩
    subcells := [supTailN15To19S10G0B0] }

def supTailN15To19S10G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4927, 6250⟩
    sWit := ⟨6469, 10000⟩
    tWit := ⟨6469, 10000⟩
    c := ⟨9, 8⟩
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
      { tL := ⟨143, 1280⟩, tR := ⟨139, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨139, 1024⟩, tR := ⟨409, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨409, 2560⟩, tR := ⟨133, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨133, 640⟩, tR := ⟨131, 512⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨131, 512⟩, tR := ⟨389, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨389, 1280⟩, tR := ⟨901, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨901, 2560⟩, tR := ⟨2, 5⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨2, 5⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 16⟩, tR := ⟨237, 500⟩, smooth := some (.line, .exact) },
      { tL := ⟨237, 500⟩, tR := ⟨1021, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1021, 2000⟩, tR := ⟨547, 1000⟩, smooth := some (.line, .exact) },
      { tL := ⟨547, 1000⟩, tR := ⟨1167, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1167, 2000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨345, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨173, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨173, 256⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨347, 512⟩, tR := ⟨6575, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6575, 9216⟩, tR := ⟨863, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨863, 1152⟩, tR := ⟨2411, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2411, 3072⟩, tR := ⟨3781, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3781, 4608⟩, tR := ⟨7891, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7891, 9216⟩, tR := ⟨685, 768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨685, 768⟩, tR := ⟨8549, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8549, 9216⟩, tR := ⟨4439, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4439, 4608⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S10G1 : SupportHGroupSpec :=
  { hLo := ⟨61527, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S10G1B0] }

def supTailN15To19Strip10 : SupportStripSpec :=
  { rhoLo := ⟨77, 20⟩
    rhoHi := ⟨347, 80⟩
    R := ⟨447, 40⟩
    bRhoHiLo := ⟨42035729, 100000000⟩
    bRhoHiHi := ⟨420357291, 1000000000⟩
    bRhoLoHi := ⟨231822507, 500000000⟩
    sRhoLo := ⟨477729, 100000⟩
    hGroups := [supTailN15To19S10G0, supTailN15To19S10G1] }

def supTailN15To19S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97829, 100000⟩
    sWit := ⟨6293, 10000⟩
    tWit := ⟨6293, 10000⟩
    c := ⟨41, 40⟩
    tau := ⟨21, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨847, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨847, 12800⟩, tR := ⟨747, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨747, 6400⟩, tR := ⟨2141, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2141, 12800⟩, tR := ⟨697, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨21, 50⟩, tR := ⟨7, 16⟩, smooth := some (.line, .exact) },
      { tL := ⟨7, 16⟩, tR := ⟨225, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨225, 512⟩, tR := ⟨113, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨113, 256⟩, tR := ⟨3817, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3817, 8000⟩, tR := ⟨16411, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16411, 32000⟩, tR := ⟨8777, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8777, 16000⟩, tR := ⟨18697, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18697, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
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

def supTailN15To19S11G0 : SupportHGroupSpec :=
  { hLo := ⟨829, 4000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S11G0B0] }

def supTailN15To19Strip11 : SupportStripSpec :=
  { rhoLo := ⟨347, 80⟩
    rhoHi := ⟨193, 40⟩
    R := ⟨243, 20⟩
    bRhoHiLo := ⟨95988557, 250000000⟩
    bRhoHiHi := ⟨383954229, 1000000000⟩
    bRhoLoHi := ⟨420357291, 1000000000⟩
    sRhoLo := ⟨2589107, 500000⟩
    hGroups := [supTailN15To19S11G0] }

def supTailN15To19S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨98503, 100000⟩
    sWit := ⟨3053, 5000⟩
    tWit := ⟨3053, 5000⟩
    c := ⟨17, 20⟩
    tau := ⟨47, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨927, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨927, 12800⟩, tR := ⟨827, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨827, 6400⟩, tR := ⟨2381, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2381, 12800⟩, tR := ⟨777, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨777, 3200⟩, tR := ⟨767, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨767, 2560⟩, tR := ⟨2281, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2281, 6400⟩, tR := ⟨5289, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨5289, 12800⟩, tR := ⟨47, 100⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨47, 100⟩, tR := ⟨1, 2⟩, smooth := some (.line, .exact) },
      { tL := ⟨1, 2⟩, tR := ⟨53, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨53, 100⟩, tR := ⟨14, 25⟩, smooth := some (.line, .exact) },
      { tL := ⟨14, 25⟩, tR := ⟨59, 100⟩, smooth := some (.line, .exact) },
      { tL := ⟨59, 100⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨8393, 12800⟩, smooth := some (.line, .upper) },
      { tL := ⟨8393, 12800⟩, tR := ⟨177, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨177, 256⟩, tR := ⟨355, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨355, 512⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨89, 128⟩, tR := ⟨6719, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6719, 9216⟩, tR := ⟨3515, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3515, 4608⟩, tR := ⟨2447, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2447, 3072⟩, tR := ⟨1913, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1913, 2304⟩, tR := ⟨7963, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7963, 9216⟩, tR := ⟨1379, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1379, 1536⟩, tR := ⟨8585, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8585, 9216⟩, tR := ⟨139, 144⟩, smooth := some (.curve, .upper) },
      { tL := ⟨139, 144⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN15To19S12G0 : SupportHGroupSpec :=
  { hLo := ⟨17241, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN15To19S12G0B0] }

def supTailN15To19Strip12 : SupportStripSpec :=
  { rhoLo := ⟨193, 40⟩
    rhoHi := ⟨29, 5⟩
    R := ⟨141, 10⟩
    bRhoHiLo := ⟨8161329, 25000000⟩
    bRhoHiHi := ⟨326453161, 1000000000⟩
    bRhoLoHi := ⟨383954229, 1000000000⟩
    sRhoLo := ⟨1398227, 250000⟩
    hGroups := [supTailN15To19S12G0] }

def supTailN15To19Cover : SupportCoverSpec :=
  { ns := [15, 16, 17, 18, 19]
    rhoStart := ⟨19, 10⟩
    rhoEnd := ⟨29, 5⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN15To19Strip00, supTailN15To19Strip01, supTailN15To19Strip02, supTailN15To19Strip03, supTailN15To19Strip04, supTailN15To19Strip05, supTailN15To19Strip06, supTailN15To19Strip07, supTailN15To19Strip08, supTailN15To19Strip09, supTailN15To19Strip10, supTailN15To19Strip11, supTailN15To19Strip12] }

end BerryEsseen
