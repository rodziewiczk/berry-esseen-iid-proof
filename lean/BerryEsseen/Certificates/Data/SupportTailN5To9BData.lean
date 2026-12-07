module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `6 ≤ n ≤ 9` on `[3, 33/10]` (`R = 31/5`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN5To9BS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨95299, 100000⟩
    sWit := ⟨5109, 10000⟩
    tWit := ⟨5109, 10000⟩
    c := ⟨59, 40⟩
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
      { tL := ⟨697, 3200⟩, tR := ⟨687, 2560⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨687, 2560⟩, tR := ⟨2041, 6400⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨2041, 6400⟩, tR := ⟨4729, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨4729, 12800⟩, tR := ⟨21, 50⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) }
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
      { tL := ⟨31, 50⟩, tR := ⟨343, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨343, 512⟩, tR := ⟨43, 64⟩, smooth := some (.line, .upper) },
      { tL := ⟨43, 64⟩, tR := ⟨345, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨345, 512⟩, tR := ⟨727, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨727, 1024⟩, tR := ⟨191, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨191, 256⟩, tR := ⟨801, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨801, 1024⟩, tR := ⟨419, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨419, 512⟩, tR := ⟨875, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨875, 1024⟩, tR := ⟨57, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨57, 64⟩, tR := ⟨949, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨949, 1024⟩, tR := ⟨493, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨493, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN5To9BS00G0 : SupportHGroupSpec :=
  { hLo := ⟨30303, 100000⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN5To9BS00G0B0] }

def supTailN5To9BStrip00 : SupportStripSpec :=
  { rhoLo := ⟨3, 1⟩
    rhoHi := ⟨33, 10⟩
    R := ⟨31, 5⟩
    bRhoHiLo := ⟨523131381, 1000000000⟩
    bRhoHiHi := ⟨261565691, 500000000⟩
    bRhoLoHi := ⟨561552813, 1000000000⟩
    sRhoLo := ⟨824621, 200000⟩
    hGroups := [supTailN5To9BS00G0] }

def supTailN5To9BCover : SupportCoverSpec :=
  { ns := [6, 7, 8, 9]
    rhoStart := ⟨3, 1⟩
    rhoEnd := ⟨33, 10⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN5To9BStrip00] }

end BerryEsseen
