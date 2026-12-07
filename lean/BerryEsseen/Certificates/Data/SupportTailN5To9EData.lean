module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `n = 9` on `[19/5, 4]` (`R = 73/10`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN5To9ES00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨3873, 4000⟩
    sWit := ⟨304, 625⟩
    tWit := ⟨304, 625⟩
    c := ⟨5, 4⟩
    tau := ⟨23, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨911, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨911, 12800⟩, tR := ⟨811, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨811, 6400⟩, tR := ⟨2333, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2333, 12800⟩, tR := ⟨761, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨761, 3200⟩, tR := ⟨751, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨751, 2560⟩, tR := ⟨2233, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨2233, 6400⟩, tR := ⟨5177, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨5177, 12800⟩, tR := ⟨23, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨23, 50⟩, tR := ⟨12657, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12657, 25600⟩, tR := ⟨6769, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6769, 12800⟩, tR := ⟨14419, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14419, 25600⟩, tR := ⟨153, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨153, 256⟩, tR := ⟨307, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨307, 512⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨4159, 6400⟩, smooth := some (.line, .upper) },
      { tL := ⟨4159, 6400⟩, tR := ⟨87, 128⟩, smooth := some (.line, .upper) },
      { tL := ⟨87, 128⟩, tR := ⟨349, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨175, 256⟩, smooth := some (.line, .upper) },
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

def supTailN5To9ES00G0 : SupportHGroupSpec :=
  { hLo := ⟨1, 4⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9ES00G0B0] }

def supTailN5To9EStrip00 : SupportStripSpec :=
  { rhoLo := ⟨19, 5⟩
    rhoHi := ⟨4, 1⟩
    R := ⟨73, 10⟩
    bRhoHiLo := ⟨224744871, 500000000⟩
    bRhoHiHi := ⟨449489743, 1000000000⟩
    bRhoLoHi := ⟨468543857, 1000000000⟩
    sRhoLo := ⟨4737087, 1000000⟩
    hGroups := [supTailN5To9ES00G0] }

def supTailN5To9ECover : SupportCoverSpec :=
  { ns := [9]
    rhoStart := ⟨19, 5⟩
    rhoEnd := ⟨4, 1⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN5To9EStrip00] }

end BerryEsseen
