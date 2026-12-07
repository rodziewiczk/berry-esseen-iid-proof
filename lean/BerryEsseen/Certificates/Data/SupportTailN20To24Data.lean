module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `20 ≤ n ≤ 24` on `[19/10, 13/2]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN20To24S00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨87213, 100000⟩
    sWit := ⟨7543, 10000⟩
    tWit := ⟨7543, 10000⟩
    c := ⟨41, 20⟩
    tau := ⟨29, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨3, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3, 256⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨2039, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2039, 102400⟩, tR := ⟨1239, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1239, 51200⟩, tR := ⟨2917, 102400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2917, 102400⟩, tR := ⟨839, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨839, 25600⟩, tR := ⟨2117, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2117, 51200⟩, tR := ⟨639, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨639, 12800⟩, tR := ⟨599, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨599, 10240⟩, tR := ⟨1717, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1717, 25600⟩, tR := ⟨3873, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3873, 51200⟩, tR := ⟨539, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨539, 6400⟩, tR := ⟨4751, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4751, 51200⟩, tR := ⟨519, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨519, 5120⟩, tR := ⟨5629, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5629, 51200⟩, tR := ⟨1517, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1517, 12800⟩, tR := ⟨6507, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6507, 51200⟩, tR := ⟨3473, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨3473, 25600⟩, tR := ⟨1477, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1477, 10240⟩, tR := ⟨489, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨489, 3200⟩, tR := ⟨8263, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨8263, 51200⟩, tR := ⟨4351, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4351, 25600⟩, tR := ⟨9141, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨9141, 51200⟩, tR := ⟨479, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨479, 2560⟩, tR := ⟨10019, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10019, 51200⟩, tR := ⟨5229, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5229, 25600⟩, tR := ⟨10897, 51200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨10897, 51200⟩, tR := ⟨1417, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1417, 6400⟩, tR := ⟨471, 2048⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨471, 2048⟩, tR := ⟨6107, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6107, 25600⟩, tR := ⟨12653, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨12653, 51200⟩, tR := ⟨3273, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3273, 12800⟩, tR := ⟨13531, 51200⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨13531, 51200⟩, tR := ⟨1397, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1397, 5120⟩, tR := ⟨14409, 51200⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) },
      { tL := ⟨14409, 51200⟩, tR := ⟨29, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨46007, 153600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨46007, 153600⟩, tR := ⟨4747, 15360⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨4747, 15360⟩, tR := ⟨12599, 38400⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨12599, 38400⟩, tR := ⟨8887, 25600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨8887, 25600⟩, tR := ⟨7031, 19200⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨7031, 19200⟩, tR := ⟨29587, 76800⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨29587, 76800⟩, tR := ⟨207, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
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
      { tL := ⟨31, 50⟩, tR := ⟨327, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨327, 512⟩, tR := ⟨41, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨41, 64⟩, tR := ⟨329, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨329, 512⟩, tR := ⟨10893, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨10893, 16384⟩, tR := ⟨5629, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5629, 8192⟩, tR := ⟨11623, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨11623, 16384⟩, tR := ⟨2997, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2997, 4096⟩, tR := ⟨12353, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨12353, 16384⟩, tR := ⟨6359, 8192⟩, smooth := some (.curve, .upper) },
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

def supTailN20To24S00G0 : SupportHGroupSpec :=
  { hLo := ⟨48929, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S00G0B0] }

def supTailN20To24Strip00 : SupportStripSpec :=
  { rhoLo := ⟨19, 10⟩
    rhoHi := ⟨327, 160⟩
    R := ⟨527, 80⟩
    bRhoHiLo := ⟨361448383, 500000000⟩
    bRhoHiHi := ⟨722896767, 1000000000⟩
    bRhoLoHi := ⟨94209063, 125000000⟩
    sRhoLo := ⟨681469, 200000⟩
    hGroups := [supTailN20To24S00G0] }

def supTailN20To24S01G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4447, 5000⟩
    sWit := ⟨7417, 10000⟩
    tWit := ⟨7417, 10000⟩
    c := ⟨39, 20⟩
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
      { tL := ⟨111, 1280⟩, tR := ⟨107, 1024⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨107, 1024⟩, tR := ⟨313, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨313, 2560⟩, tR := ⟨717, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨717, 5120⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨899, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨899, 5120⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨1081, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1081, 5120⟩, tR := ⟨293, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨293, 1280⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨209, 640⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨209, 640⟩, tR := ⟨113, 320⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨113, 320⟩, tR := ⟨243, 640⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨243, 640⟩, tR := ⟨13, 32⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨3617, 8000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3617, 8000⟩, tR := ⟨15811, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15811, 32000⟩, tR := ⟨8577, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8577, 16000⟩, tR := ⟨18497, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18497, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S01G0 : SupportHGroupSpec :=
  { hLo := ⟨22857, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S01G0B0] }

def supTailN20To24Strip01 : SupportStripSpec :=
  { rhoLo := ⟨327, 160⟩
    rhoHi := ⟨35, 16⟩
    R := ⟨55, 8⟩
    bRhoHiLo := ⟨347033421, 500000000⟩
    bRhoHiHi := ⟨694066843, 1000000000⟩
    bRhoLoHi := ⟨722896767, 1000000000⟩
    sRhoLo := ⟨3489543, 1000000⟩
    hGroups := [supTailN20To24S01G0] }

def supTailN20To24S02G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨90333, 100000⟩
    sWit := ⟨913, 1250⟩
    tWit := ⟨913, 1250⟩
    c := ⟨15, 8⟩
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
      { tL := ⟨101, 640⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨293, 1280⟩, tR := ⟨1263, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1263, 5120⟩, tR := ⟨677, 2560⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨677, 2560⟩, tR := ⟨289, 1024⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨289, 1024⟩, tR := ⟨3, 10⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨209, 640⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨209, 640⟩, tR := ⟨113, 320⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨113, 320⟩, tR := ⟨243, 640⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨243, 640⟩, tR := ⟨13, 32⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨3617, 8000⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨3617, 8000⟩, tR := ⟨15811, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15811, 32000⟩, tR := ⟨8577, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8577, 16000⟩, tR := ⟨18497, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18497, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S02G0 : SupportHGroupSpec :=
  { hLo := ⟨8579, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S02G0B0] }

def supTailN20To24Strip02 : SupportStripSpec :=
  { rhoLo := ⟨35, 16⟩
    rhoHi := ⟨373, 160⟩
    R := ⟨573, 80⟩
    bRhoHiLo := ⟨66704563, 100000000⟩
    bRhoHiHi := ⟨667045631, 1000000000⟩
    bRhoLoHi := ⟨694066843, 1000000000⟩
    sRhoLo := ⟨3575633, 1000000⟩
    hGroups := [supTailN20To24S02G0] }

def supTailN20To24S03G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3659, 4000⟩
    sWit := ⟨3601, 5000⟩
    tWit := ⟨3601, 5000⟩
    c := ⟨9, 5⟩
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
      { tL := ⟨1613, 12800⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨511, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom (.coord .poly6 .cosAdd .right) .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨573, 1600⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨573, 1600⟩, tR := ⟨13, 32⟩, smooth := some ((.coord .poly6 .cosAdd .right), .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨209, 512⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨209, 512⟩, tR := ⟨105, 256⟩, smooth := some ((.coord .cos .cosAdd .right), .exact) },
      { tL := ⟨105, 256⟩, tR := ⟨3617, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3617, 8000⟩, tR := ⟨15811, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15811, 32000⟩, tR := ⟨8577, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8577, 16000⟩, tR := ⟨18497, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18497, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S03G0 : SupportHGroupSpec :=
  { hLo := ⟨10101, 25000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S03G0B0] }

def supTailN20To24Strip03 : SupportStripSpec :=
  { rhoLo := ⟨373, 160⟩
    rhoHi := ⟨99, 40⟩
    R := ⟨149, 20⟩
    bRhoHiLo := ⟨641703621, 1000000000⟩
    bRhoHiHi := ⟨320851811, 500000000⟩
    bRhoLoHi := ⟨667045631, 1000000000⟩
    sRhoLo := ⟨3665341, 1000000⟩
    hGroups := [supTailN20To24S03G0] }

def supTailN20To24S04G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨93219, 100000⟩
    sWit := ⟨667, 625⟩
    tWit := ⟨667, 625⟩
    c := ⟨9, 5⟩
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
      { tL := ⟨1417, 6400⟩, tR := ⟨3273, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3273, 12800⟩, tR := ⟨29, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨29, 100⟩, tR := ⟨8537, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨8537, 25600⟩, tR := ⟨193, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨193, 512⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨195, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨195, 512⟩, tR := ⟨6859, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨6859, 16000⟩, tR := ⟨30497, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨30497, 64000⟩, tR := ⟨16779, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16779, 32000⟩, tR := ⟨36619, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨36619, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S04G0 : SupportHGroupSpec :=
  { hLo := ⟨36199, 100000⟩
    hHi := ⟨136199, 200000⟩
    subcells := [supTailN20To24S04G0B0] }

def supTailN20To24S04G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨73229, 100000⟩
    sWit := ⟨8611, 10000⟩
    tWit := ⟨8611, 10000⟩
    c := ⟨69, 40⟩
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
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4509, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4509, 12800⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S04G1 : SupportHGroupSpec :=
  { hLo := ⟨136199, 200000⟩
    hHi := ⟨336199, 400000⟩
    subcells := [supTailN20To24S04G1B0] }

def supTailN20To24S04G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨27091, 50000⟩
    sWit := ⟨7907, 10000⟩
    tWit := ⟨7907, 10000⟩
    c := ⟨69, 40⟩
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
      { tL := ⟨511, 2560⟩, tR := ⟨1513, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1513, 6400⟩, tR := ⟨3497, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3497, 12800⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨4509, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4509, 12800⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S04G2 : SupportHGroupSpec :=
  { hLo := ⟨336199, 400000⟩
    hHi := ⟨736199, 800000⟩
    subcells := [supTailN20To24S04G2B0] }

def supTailN20To24S04G3B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨19567, 50000⟩
    sWit := ⟨911, 1250⟩
    tWit := ⟨911, 1250⟩
    c := ⟨69, 40⟩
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
      { tL := ⟨551, 5120⟩, tR := ⟨1613, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1613, 12800⟩, tR := ⟨3697, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨3697, 25600⟩, tR := ⟨521, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨521, 3200⟩, tR := ⟨4639, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4639, 25600⟩, tR := ⟨511, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨511, 2560⟩, tR := ⟨5581, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5581, 25600⟩, tR := ⟨1513, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1513, 6400⟩, tR := ⟨6523, 25600⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨6523, 25600⟩, tR := ⟨3497, 12800⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨3497, 12800⟩, tR := ⟨1493, 5120⟩, mode := (.twoCorner .exact .poly6 .cosAdd) },
      { tL := ⟨1493, 5120⟩, tR := ⟨31, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨31, 100⟩, tR := ⟨8477, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨8477, 25600⟩, tR := ⟨4509, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4509, 12800⟩, tR := ⟨9559, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9559, 25600⟩, tR := ⟨101, 256⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S04G3 : SupportHGroupSpec :=
  { hLo := ⟨736199, 800000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S04G3B0] }

def supTailN20To24Strip04 : SupportStripSpec :=
  { rhoLo := ⟨99, 40⟩
    rhoHi := ⟨221, 80⟩
    R := ⟨321, 40⟩
    bRhoHiLo := ⟨297789331, 500000000⟩
    bRhoHiHi := ⟨595578663, 1000000000⟩
    bRhoLoHi := ⟨320851811, 500000000⟩
    sRhoLo := ⟨3758407, 1000000⟩
    hGroups := [supTailN20To24S04G0, supTailN20To24S04G1, supTailN20To24S04G2, supTailN20To24S04G3] }

def supTailN20To24S05G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨94473, 100000⟩
    sWit := ⟨1071, 1000⟩
    tWit := ⟨1071, 1000⟩
    c := ⟨67, 40⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨131, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨131, 2560⟩, tR := ⟨111, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨111, 1280⟩, tR := ⟨313, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨313, 2560⟩, tR := ⟨101, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨101, 640⟩, tR := ⟨99, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨99, 512⟩, tR := ⟨293, 1280⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨293, 1280⟩, tR := ⟨677, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨677, 2560⟩, tR := ⟨3, 10⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨869, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨869, 2560⟩, tR := ⟨97, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨97, 256⟩, tR := ⟨195, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨195, 512⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨1721, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1721, 4000⟩, tR := ⟨7643, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7643, 16000⟩, tR := ⟨4201, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4201, 8000⟩, tR := ⟨9161, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9161, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S05G0 : SupportHGroupSpec :=
  { hLo := ⟨16393, 50000⟩
    hHi := ⟨66393, 100000⟩
    subcells := [supTailN20To24S05G0B0] }

def supTailN20To24S05G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3739, 5000⟩
    sWit := ⟨8501, 10000⟩
    tWit := ⟨8501, 10000⟩
    c := ⟨8, 5⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨887, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨887, 25600⟩, tR := ⟨687, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨9171, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨9171, 25600⟩, tR := ⟨203, 512⟩, smooth := some (.line, .exact) },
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
      { tL := ⟨167, 256⟩, tR := ⟨5699, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5699, 8192⟩, tR := ⟨3027, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3027, 4096⟩, tR := ⟨6409, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6409, 8192⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨7119, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7119, 8192⟩, tR := ⟨3737, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3737, 4096⟩, tR := ⟨7829, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7829, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN20To24S05G1 : SupportHGroupSpec :=
  { hLo := ⟨66393, 100000⟩
    hHi := ⟨166393, 200000⟩
    subcells := [supTailN20To24S05G1B0] }

def supTailN20To24S05G2B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨55483, 100000⟩
    sWit := ⟨1409, 2000⟩
    tWit := ⟨1409, 2000⟩
    c := ⟨63, 40⟩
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
      { tL := ⟨3721, 12800⟩, tR := ⟨33, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨33, 100⟩, tR := ⟨4687, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨4687, 12800⟩, tR := ⟨103, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨449, 1000⟩, smooth := some (.line, .exact) },
      { tL := ⟨449, 1000⟩, tR := ⟨1967, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1967, 4000⟩, tR := ⟨1069, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1069, 2000⟩, tR := ⟨2309, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2309, 4000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S05G2 : SupportHGroupSpec :=
  { hLo := ⟨166393, 200000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S05G2B0] }

def supTailN20To24Strip05 : SupportStripSpec :=
  { rhoLo := ⟨221, 80⟩
    rhoHi := ⟨61, 20⟩
    R := ⟨43, 5⟩
    bRhoHiLo := ⟨554813693, 1000000000⟩
    bRhoHiHi := ⟨277406847, 500000000⟩
    bRhoLoHi := ⟨595578663, 1000000000⟩
    sRhoLo := ⟨3953657, 1000000⟩
    hGroups := [supTailN20To24S05G0, supTailN20To24S05G1, supTailN20To24S05G2] }

def supTailN20To24S06G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨47703, 50000⟩
    sWit := ⟨10733, 10000⟩
    tWit := ⟨10733, 10000⟩
    c := ⟨31, 20⟩
    tau := ⟨8, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨687, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 12800⟩, tR := ⟨587, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨587, 6400⟩, tR := ⟨1661, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1661, 12800⟩, tR := ⟨537, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨537, 3200⟩, tR := ⟨527, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨527, 2560⟩, tR := ⟨1561, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨1561, 6400⟩, tR := ⟨3609, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨3609, 12800⟩, tR := ⟨8, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨8, 25⟩, tR := ⟨49, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨49, 128⟩, tR := ⟨197, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨197, 512⟩, tR := ⟨99, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨99, 256⟩, tR := ⟨3467, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3467, 8000⟩, tR := ⟨15361, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨15361, 32000⟩, tR := ⟨8427, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8427, 16000⟩, tR := ⟨18347, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18347, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S06G0 : SupportHGroupSpec :=
  { hLo := ⟨14981, 50000⟩
    hHi := ⟨64981, 100000⟩
    subcells := [supTailN20To24S06G0B0] }

def supTailN20To24S06G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨7601, 10000⟩
    sWit := ⟨6823, 10000⟩
    tWit := ⟨6823, 10000⟩
    c := ⟨57, 40⟩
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
      { tL := ⟨127, 1280⟩, tR := ⟨123, 1024⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨123, 1024⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨829, 5120⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨829, 5120⟩, tR := ⟨117, 640⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨117, 640⟩, tR := ⟨1979, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1979, 10240⟩, tR := ⟨1043, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1043, 5120⟩, tR := ⟨2193, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2193, 10240⟩, tR := ⟨115, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨115, 512⟩, tR := ⟨2407, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2407, 10240⟩, tR := ⟨1257, 5120⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1257, 5120⟩, tR := ⟨2621, 10240⟩, mode := (.twoCorner .exact .poly6 .poly4) },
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
      { tL := ⟨7, 20⟩, tR := ⟨1961, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨1961, 5120⟩, tR := ⟨213, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨107, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨107, 256⟩, tR := ⟨215, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨215, 512⟩, tR := ⟨56311, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨56311, 128000⟩, tR := ⟨7359, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7359, 16000⟩, tR := ⟨61433, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨61433, 128000⟩, tR := ⟨31997, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨31997, 64000⟩, tR := ⟨17279, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17279, 32000⟩, tR := ⟨37119, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37119, 64000⟩, tR := ⟨76799, 128000⟩, smooth := some (.line, .exact) },
      { tL := ⟨76799, 128000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S06G1 : SupportHGroupSpec :=
  { hLo := ⟨64981, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S06G1B0] }

def supTailN20To24Strip06 : SupportStripSpec :=
  { rhoLo := ⟨61, 20⟩
    rhoHi := ⟨267, 80⟩
    R := ⟨367, 40⟩
    bRhoHiLo := ⟨518651783, 1000000000⟩
    bRhoHiHi := ⟨64831473, 125000000⟩
    bRhoLoHi := ⟨277406847, 500000000⟩
    sRhoLo := ⟨4159627, 1000000⟩
    hGroups := [supTailN20To24S06G0, supTailN20To24S06G1] }

def supTailN20To24S07G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨2403, 2500⟩
    sWit := ⟨1659, 2500⟩
    tWit := ⟨1659, 2500⟩
    c := ⟨53, 40⟩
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
      { tL := ⟨1853, 12800⟩, tR := ⟨4257, 25600⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨4257, 25600⟩, tR := ⟨601, 3200⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨601, 3200⟩, tR := ⟨5359, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨5359, 25600⟩, tR := ⟨591, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨591, 2560⟩, tR := ⟨6461, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨6461, 25600⟩, tR := ⟨1753, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1753, 6400⟩, tR := ⟨4057, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4057, 12800⟩, tR := ⟨9, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 25⟩, tR := ⟨1251, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1251, 3200⟩, tR := ⟨27, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨27, 64⟩, tR := ⟨217, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨217, 512⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨3717, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3717, 8000⟩, tR := ⟨16111, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16111, 32000⟩, tR := ⟨8677, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8677, 16000⟩, tR := ⟨18597, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18597, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨333, 512⟩, smooth := some (.line, .upper) },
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

def supTailN20To24S07G0 : SupportHGroupSpec :=
  { hLo := ⟨13793, 50000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S07G0B0] }

def supTailN20To24Strip07 : SupportStripSpec :=
  { rhoLo := ⟨267, 80⟩
    rhoHi := ⟨29, 8⟩
    R := ⟨39, 4⟩
    bRhoHiLo := ⟨486446769, 1000000000⟩
    bRhoHiHi := ⟨48644677, 100000000⟩
    bRhoLoHi := ⟨64831473, 125000000⟩
    sRhoLo := ⟨4374803, 1000000⟩
    hGroups := [supTailN20To24S07G0] }

def supTailN20To24S08G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨96679, 100000⟩
    sWit := ⟨3269, 5000⟩
    tWit := ⟨3269, 5000⟩
    c := ⟨49, 40⟩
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
      { tL := ⟨4169, 12800⟩, tR := ⟨37, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨37, 100⟩, tR := ⟨10261, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨10261, 25600⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7559, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7559, 16000⟩, tR := ⟨32597, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32597, 64000⟩, tR := ⟨17479, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17479, 32000⟩, tR := ⟨37319, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37319, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨339, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨339, 512⟩, tR := ⟨85, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨85, 128⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨5797, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨5797, 8192⟩, tR := ⟨3069, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3069, 4096⟩, tR := ⟨6479, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6479, 8192⟩, tR := ⟨1705, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1705, 2048⟩, tR := ⟨7161, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7161, 8192⟩, tR := ⟨3751, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3751, 4096⟩, tR := ⟨7843, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7843, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN20To24S08G0 : SupportHGroupSpec :=
  { hLo := ⟨25559, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S08G0B0] }

def supTailN20To24Strip08 : SupportStripSpec :=
  { rhoLo := ⟨29, 8⟩
    rhoHi := ⟨313, 80⟩
    R := ⟨413, 40⟩
    bRhoHiLo := ⟨893848, 1953125⟩
    bRhoHiHi := ⟨457650177, 1000000000⟩
    bRhoLoHi := ⟨48644677, 100000000⟩
    sRhoLo := ⟨4597893, 1000000⟩
    hGroups := [supTailN20To24S08G0] }

def supTailN20To24S09G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨777, 800⟩
    sWit := ⟨6451, 10000⟩
    tWit := ⟨6451, 10000⟩
    c := ⟨47, 40⟩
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
      { tL := ⟨9, 25⟩, tR := ⟨5029, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨5029, 12800⟩, tR := ⟨109, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨109, 256⟩, tR := ⟨219, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨55, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨55, 128⟩, tR := ⟨1871, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1871, 4000⟩, tR := ⟨8093, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8093, 16000⟩, tR := ⟨4351, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4351, 8000⟩, tR := ⟨9311, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨9311, 16000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S09G0 : SupportHGroupSpec :=
  { hLo := ⟨23809, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S09G0B0] }

def supTailN20To24Strip09 : SupportStripSpec :=
  { rhoLo := ⟨313, 80⟩
    rhoHi := ⟨21, 5⟩
    R := ⟨109, 10⟩
    bRhoHiLo := ⟨21589889, 50000000⟩
    bRhoHiHi := ⟨431797781, 1000000000⟩
    bRhoLoHi := ⟨457650177, 1000000000⟩
    sRhoLo := ⟨24139, 5000⟩
    hGroups := [supTailN20To24S09G0] }

def supTailN20To24S10G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨97783, 100000⟩
    sWit := ⟨10737, 10000⟩
    tWit := ⟨10737, 10000⟩
    c := ⟨9, 8⟩
    tau := ⟨7, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨147, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨147, 2560⟩, tR := ⟨127, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨127, 1280⟩, tR := ⟨361, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨361, 2560⟩, tR := ⟨117, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨117, 640⟩, tR := ⟨115, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨115, 512⟩, tR := ⟨341, 1280⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨341, 1280⟩, tR := ⟨789, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨789, 2560⟩, tR := ⟨7, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨7, 20⟩, tR := ⟨103, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 256⟩, tR := ⟨207, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨207, 512⟩, tR := ⟨13, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨13, 32⟩, tR := ⟨449, 1000⟩, smooth := some (.line, .exact) },
      { tL := ⟨449, 1000⟩, tR := ⟨1967, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1967, 4000⟩, tR := ⟨1069, 2000⟩, smooth := some (.line, .exact) },
      { tL := ⟨1069, 2000⟩, tR := ⟨2309, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2309, 4000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨169, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨169, 256⟩, tR := ⟨339, 512⟩, smooth := some (.line, .upper) },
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

def supTailN20To24S10G0 : SupportHGroupSpec :=
  { hLo := ⟨10471, 50000⟩
    hHi := ⟨60471, 100000⟩
    subcells := [supTailN20To24S10G0B0] }

def supTailN20To24S10G1B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨15929, 20000⟩
    sWit := ⟨1271, 2000⟩
    tWit := ⟨1271, 2000⟩
    c := ⟨21, 20⟩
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
      { tL := ⟨1949, 12800⟩, tR := ⟨4481, 25600⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨4481, 25600⟩, tR := ⟨633, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨633, 3200⟩, tR := ⟨623, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨623, 2560⟩, tR := ⟨6813, 25600⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨6813, 25600⟩, tR := ⟨1849, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1849, 6400⟩, tR := ⟨4281, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4281, 12800⟩, tR := ⟨19, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨19, 50⟩, tR := ⟨221, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨221, 512⟩, tR := ⟨111, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨111, 256⟩, tR := ⟨223, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨223, 512⟩, tR := ⟨7559, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7559, 16000⟩, tR := ⟨32597, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨32597, 64000⟩, tR := ⟨17479, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17479, 32000⟩, tR := ⟨37319, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37319, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨341, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨341, 512⟩, tR := ⟨171, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨171, 256⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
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

def supTailN20To24S10G1 : SupportHGroupSpec :=
  { hLo := ⟨60471, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S10G1B0] }

def supTailN20To24Strip10 : SupportStripSpec :=
  { rhoLo := ⟨21, 5⟩
    rhoHi := ⟨191, 40⟩
    R := ⟨241, 20⟩
    bRhoHiLo := ⟨387415539, 1000000000⟩
    bRhoHiHi := ⟨19370777, 50000000⟩
    bRhoLoHi := ⟨431797781, 1000000000⟩
    sRhoLo := ⟨1012719, 200000⟩
    hGroups := [supTailN20To24S10G0, supTailN20To24S10G1] }

def supTailN20To24S11G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨49119, 50000⟩
    sWit := ⟨1237, 2000⟩
    tWit := ⟨1237, 2000⟩
    c := ⟨37, 40⟩
    tau := ⟨41, 100⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨831, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨831, 12800⟩, tR := ⟨731, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨731, 6400⟩, tR := ⟨2093, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2093, 12800⟩, tR := ⟨681, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨681, 3200⟩, tR := ⟨671, 2560⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨671, 2560⟩, tR := ⟨1993, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1993, 6400⟩, tR := ⟨4617, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4617, 12800⟩, tR := ⟨41, 100⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨41, 100⟩, tR := ⟨229, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨229, 512⟩, tR := ⟨115, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨115, 256⟩, tR := ⟨231, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨231, 512⟩, tR := ⟨7759, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7759, 16000⟩, tR := ⟨33197, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨33197, 64000⟩, tR := ⟨17679, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨17679, 32000⟩, tR := ⟨37519, 64000⟩, smooth := some (.line, .exact) },
      { tL := ⟨37519, 64000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4159, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4159, 6400⟩, tR := ⟨87, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨349, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨175, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨175, 256⟩, tR := ⟨6623, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6623, 9216⟩, tR := ⟨3473, 4608⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3473, 4608⟩, tR := ⟨2423, 3072⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2423, 3072⟩, tR := ⟨949, 1152⟩, smooth := some (.curve, .upper) },
      { tL := ⟨949, 1152⟩, tR := ⟨7915, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7915, 9216⟩, tR := ⟨1373, 1536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1373, 1536⟩, tR := ⟨8561, 9216⟩, smooth := some (.curve, .upper) },
      { tL := ⟨8561, 9216⟩, tR := ⟨2221, 2304⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2221, 2304⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN20To24S11G0 : SupportHGroupSpec :=
  { hLo := ⟨18691, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S11G0B0] }

def supTailN20To24Strip11 : SupportStripSpec :=
  { rhoLo := ⟨191, 40⟩
    rhoHi := ⟨107, 20⟩
    R := ⟨66, 5⟩
    bRhoHiLo := ⟨350826333, 1000000000⟩
    bRhoHiHi := ⟨175413167, 500000000⟩
    bRhoLoHi := ⟨19370777, 50000000⟩
    sRhoLo := ⟨5549831, 1000000⟩
    hGroups := [supTailN20To24S11G0] }

def supTailN20To24S12G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨9881, 10000⟩
    sWit := ⟨3001, 5000⟩
    tWit := ⟨3001, 5000⟩
    c := ⟨31, 40⟩
    tau := ⟨9, 20⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨179, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨179, 2560⟩, tR := ⟨159, 1280⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨159, 1280⟩, tR := ⟨457, 2560⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨457, 2560⟩, tR := ⟨149, 640⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨149, 640⟩, tR := ⟨147, 512⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨147, 512⟩, tR := ⟨437, 1280⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨437, 1280⟩, tR := ⟨1013, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1013, 2560⟩, tR := ⟨9, 20⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 20⟩, tR := ⟨29, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨29, 64⟩, tR := ⟨233, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨233, 512⟩, tR := ⟨117, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨117, 256⟩, tR := ⟨3917, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨3917, 8000⟩, tR := ⟨16711, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨16711, 32000⟩, tR := ⟨8877, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8877, 16000⟩, tR := ⟨18797, 32000⟩, smooth := some (.line, .exact) },
      { tL := ⟨18797, 32000⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN20To24S12G0 : SupportHGroupSpec :=
  { hLo := ⟨1923, 12500⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN20To24S12G0B0] }

def supTailN20To24Strip12 : SupportStripSpec :=
  { rhoLo := ⟨107, 20⟩
    rhoHi := ⟨13, 2⟩
    R := ⟨31, 2⟩
    bRhoHiLo := ⟨294361719, 1000000000⟩
    bRhoHiHi := ⟨7359043, 25000000⟩
    bRhoLoHi := ⟨175413167, 500000000⟩
    sRhoLo := ⟨1512913, 250000⟩
    hGroups := [supTailN20To24S12G0] }

def supTailN20To24Cover : SupportCoverSpec :=
  { ns := [20, 21, 22, 23, 24]
    rhoStart := ⟨19, 10⟩
    rhoEnd := ⟨13, 2⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN20To24Strip00, supTailN20To24Strip01, supTailN20To24Strip02, supTailN20To24Strip03, supTailN20To24Strip04, supTailN20To24Strip05, supTailN20To24Strip06, supTailN20To24Strip07, supTailN20To24Strip08, supTailN20To24Strip09, supTailN20To24Strip10, supTailN20To24Strip11, supTailN20To24Strip12] }

end BerryEsseen
