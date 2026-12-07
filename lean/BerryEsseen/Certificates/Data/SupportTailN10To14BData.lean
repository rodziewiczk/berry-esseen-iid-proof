module

public import BerryEsseen.Certificates.SupportPrawitzData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `11 ≤ n ≤ 14` on `[21/5, 5]` (`R = 2r + 5/2`) — Pure Certificate Data

Contains pure finite certificate data (`SupportSubcellSpec`, `SupportHGroupSpec`,
`SupportStripSpec`, `SupportCoverSpec`), importing solely `SupportPrawitzData`.
-/

@[expose] public section

namespace BerryEsseen

def supTailN10To14BS00G0B0 : SupportSubcellSpec :=
  { betaLo := ⟨0, 1⟩
    betaHi := ⟨4899, 5000⟩
    sWit := ⟨1251, 2000⟩
    tWit := ⟨1251, 2000⟩
    c := ⟨39, 40⟩
    tau := ⟨12, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 512⟩, tR := ⟨1, 256⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 256⟩, tR := ⟨1, 128⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 128⟩, tR := ⟨1, 64⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨1, 64⟩, tR := ⟨943, 12800⟩, mode := (.geom (.coord .poly6 .poly4 .right) .exact .poly6 .poly4 .right) },
      { tL := ⟨943, 12800⟩, tR := ⟨843, 6400⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨843, 6400⟩, tR := ⟨2429, 12800⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨2429, 12800⟩, tR := ⟨793, 3200⟩, mode := (.twoCorner .exact .poly6 .poly4) },
      { tL := ⟨793, 3200⟩, tR := ⟨783, 2560⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨783, 2560⟩, tR := ⟨2329, 6400⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨2329, 6400⟩, tR := ⟨5401, 12800⟩, mode := (.geom .line .exact .poly6 .cosAdd .right) },
      { tL := ⟨5401, 12800⟩, tR := ⟨12, 25⟩, mode := (.geom .line .exact .cos .cosAdd .right) }
    ]
    highPanels := [
      { tL := ⟨12, 25⟩, tR := ⟨103, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨103, 200⟩, tR := ⟨11, 20⟩, smooth := some (.line, .exact) },
      { tL := ⟨11, 20⟩, tR := ⟨117, 200⟩, smooth := some (.line, .exact) },
      { tL := ⟨117, 200⟩, tR := ⟨31, 50⟩, smooth := some (.line, .exact) },
      { tL := ⟨31, 50⟩, tR := ⟨16661, 25600⟩, smooth := some (.line, .upper) },
      { tL := ⟨16661, 25600⟩, tR := ⟨349, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨349, 512⟩, tR := ⟨175, 256⟩, smooth := some (.line, .upper) },
      { tL := ⟨175, 256⟩, tR := ⟨351, 512⟩, smooth := some (.line, .upper) },
      { tL := ⟨351, 512⟩, tR := ⟨7341, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7341, 10240⟩, tR := ⟨3831, 5120⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3831, 5120⟩, tR := ⟨7983, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7983, 10240⟩, tR := ⟨519, 640⟩, smooth := some (.curve, .upper) },
      { tL := ⟨519, 640⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨4473, 5120⟩, smooth := some (.curve, .upper) },
      { tL := ⟨4473, 5120⟩, tR := ⟨9267, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9267, 10240⟩, tR := ⟨2397, 2560⟩, smooth := some (.curve, .upper) },
      { tL := ⟨2397, 2560⟩, tR := ⟨9909, 10240⟩, smooth := some (.curve, .upper) },
      { tL := ⟨9909, 10240⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

def supTailN10To14BS00G0 : SupportHGroupSpec :=
  { hLo := ⟨1, 5⟩
    hHi := ⟨1, 1⟩
    subcells := [supTailN10To14BS00G0B0] }

def supTailN10To14BStrip00 : SupportStripSpec :=
  { rhoLo := ⟨21, 5⟩
    rhoHi := ⟨5, 1⟩
    R := ⟨25, 2⟩
    bRhoHiLo := ⟨372281323, 1000000000⟩
    bRhoHiHi := ⟨93070331, 250000000⟩
    bRhoLoHi := ⟨431797781, 1000000000⟩
    sRhoLo := ⟨1012719, 200000⟩
    hGroups := [supTailN10To14BS00G0] }

def supTailN10To14BCover : SupportCoverSpec :=
  { ns := [11, 12, 13, 14]
    rhoStart := ⟨21, 5⟩
    rhoEnd := ⟨5, 1⟩
    eps := ⟨1, 1024⟩
    target := ⟨4097, 10000⟩
    strips := [supTailN10To14BStrip00] }

end BerryEsseen
