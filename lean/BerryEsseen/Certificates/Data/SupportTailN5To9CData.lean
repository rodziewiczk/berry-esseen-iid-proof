module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `7 ≤ n ≤ 9` on `[33/10, 71/20]` (`R = 33/5`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN5To9CS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨95951, 100000⟩
    sWit := ⟨5017, 10000⟩
    tWit := ⟨5017, 10000⟩
    c := ⟨11, 8⟩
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
      { tL := ⟨729, 3200⟩, tR := ⟨719, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨719, 2560⟩, tR := ⟨2137, 6400⟩, mode := (.geom .line .exact .poly6 .poly4 .right) },
      { tL := ⟨2137, 6400⟩, tR := ⟨4953, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4953, 12800⟩, tR := ⟨11, 25⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨11, 25⟩, tR := ⟨7557, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨7557, 16000⟩, tR := ⟨4037, 8000⟩, smooth := some (.line, .exact) },
      { tL := ⟨4037, 8000⟩, tR := ⟨8591, 16000⟩, smooth := some (.line, .exact) },
      { tL := ⟨8591, 16000⟩, tR := ⟨2277, 4000⟩, smooth := some (.line, .exact) },
      { tL := ⟨2277, 4000⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨309, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨309, 512⟩, tR := ⟨155, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨155, 256⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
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

def supTailN5To9CS00G0 : SupportHGroupSpec :=
  { hLo := ⟨28169, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9CS00G0B0] }

def supTailN5To9CStrip00 : SupportStripSpec :=
  { rhoLo := ⟨33, 10⟩
    rhoHi := ⟨71, 20⟩
    R := ⟨33, 5⟩
    bRhoHiLo := ⟨494498843, 1000000000⟩
    bRhoHiHi := ⟨123624711, 250000000⟩
    bRhoLoHi := ⟨261565691, 500000000⟩
    sRhoLo := ⟨2173131, 500000⟩
    hGroups := [supTailN5To9CS00G0] }

def supTailN5To9CCover : SupportCoverSpec :=
  { ns := [7, 8, 9]
    rhoStart := ⟨33, 10⟩
    rhoEnd := ⟨71, 20⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN5To9CStrip00] }

end BerryEsseen
