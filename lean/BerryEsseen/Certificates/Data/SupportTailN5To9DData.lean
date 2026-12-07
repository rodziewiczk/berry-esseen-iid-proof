module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `8 ≤ n ≤ 9` on `[71/20, 19/5]` (`R = 7`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN5To9DS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨24119, 25000⟩
    sWit := ⟨617, 1250⟩
    tWit := ⟨617, 1250⟩
    c := ⟨13, 10⟩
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
      { tL := ⟨149, 640⟩, tR := ⟨147, 512⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨147, 512⟩, tR := ⟨437, 1280⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨437, 1280⟩, tR := ⟨1013, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨1013, 2560⟩, tR := ⟨9, 20⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨9, 20⟩, tR := ⟨4991, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨4991, 10240⟩, tR := ⟨2687, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2687, 5120⟩, tR := ⟨5757, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5757, 10240⟩, tR := ⟨307, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨307, 512⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨309, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨309, 512⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN5To9DS00G0 : SupportHGroupSpec :=
  { hLo := ⟨5263, 20000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9DS00G0B0] }

def supTailN5To9DStrip00 : SupportStripSpec :=
  { rhoLo := ⟨71, 20⟩
    rhoHi := ⟨19, 5⟩
    R := ⟨7, 1⟩
    bRhoHiLo := ⟨29283991, 62500000⟩
    bRhoHiHi := ⟨468543857, 1000000000⟩
    bRhoLoHi := ⟨123624711, 250000000⟩
    sRhoLo := ⟨4538997, 1000000⟩
    hGroups := [supTailN5To9DS00G0] }

def supTailN5To9DCover : SupportCoverSpec :=
  { ns := [8, 9]
    rhoStart := ⟨71, 20⟩
    rhoEnd := ⟨19, 5⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN5To9DStrip00] }

end BerryEsseen
