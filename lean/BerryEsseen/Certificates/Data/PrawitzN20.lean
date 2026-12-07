module

public import BerryEsseen.Certificates.PrawitzCellData

/-!
# Prawitz Certificate Data for n = 20..39 on [6/5, 19/10]

Generated deterministically from `UNCONDITIONAL_SURROGATE_H_PLAN_V1`
(schedule SHA-256 `26dc2927c567396712103e480b252068f1464bca32463e380aa98064d8a008cd`).

Contains pure finite certificate data only (`PrawitzHCellSpec`,
`PrawitzRhoStripSpec`, `PrawitzCoverSpec`), importing solely
`BerryEsseen.Certificates.PrawitzCellData`.
-/

@[expose] public section

namespace BerryEsseen

/-- Strip 00, cell 0 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [935619/1000000, 1935619/2000000]`, 58 panels, max sharpened score ≤ 0.409668354 < 0.4097). -/
def prawitzN20S00C0 : PrawitzHCellSpec :=
  { hLo := ⟨935619, 1000000⟩
    hHi := ⟨1935619, 2000000⟩
    zetaLo := ⟨935619, 1000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12651, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9113, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1583, 68719476736⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17041, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨78347, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord (.const ⟨459833525387, 1099511627776⟩)), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨6373, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6373, 12800⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨7591, 12800⟩, smooth := some ((.coord (.const ⟨15450501703, 549755813888⟩)), .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨23070290239, 549755813888⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨32191, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨32191, 51200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 00, cell 1 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [1935619/2000000, 3935619/4000000]`, 62 panels, max sharpened score ≤ 0.409695061 < 0.4097). -/
def prawitzN20S00C1 : PrawitzHCellSpec :=
  { hLo := ⟨1935619, 2000000⟩
    hHi := ⟨3935619, 4000000⟩
    zetaLo := ⟨1935619, 2000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12651, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9113, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1583, 68719476736⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17041, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨44543, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨29263, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨376389972553, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨31953377479, 137438953472⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨42398772671, 1099511627776⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨255203, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨255203, 409600⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨6779, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6779, 8192⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 00, cell 2 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [3935619/4000000, 7935619/8000000]`, 64 panels, max sharpened score ≤ 0.409675903 < 0.4097). -/
def prawitzN20S00C2 : PrawitzHCellSpec :=
  { hLo := ⟨3935619, 4000000⟩
    hHi := ⟨7935619, 8000000⟩
    zetaLo := ⟨3935619, 4000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12651, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9113, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1583, 68719476736⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17041, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨44543, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨29263, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨90523, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨94393670743, 274877906944⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨257208002395, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨43509230521, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨63607, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨63607, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨509, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨509, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 00, cell 3 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [7935619/8000000, 15935619/16000000]`, 64 panels, max sharpened score ≤ 0.409670624 < 0.4097). -/
def prawitzN20S00C3 : PrawitzHCellSpec :=
  { hLo := ⟨7935619, 8000000⟩
    hHi := ⟨15935619, 16000000⟩
    zetaLo := ⟨7935619, 8000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12651, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9113, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1583, 68719476736⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17041, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨44543, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨29263, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨90523, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨94393670743, 274877906944⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨257208002395, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨43509230521, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some ((.coord (.const ⟨68707108115, 1099511627776⟩)), .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨1629, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1629, 2048⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 00, cell 4 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [15935619/16000000, 31935619/32000000]`, 62 panels, max sharpened score ≤ 0.409671407 < 0.4097). -/
def prawitzN20S00C4 : PrawitzHCellSpec :=
  { hLo := ⟨15935619, 16000000⟩
    hHi := ⟨31935619, 32000000⟩
    zetaLo := ⟨15935619, 16000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨11765, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨16979, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨2955, 137438953472⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31875, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨5219, 137438953472⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨53255, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨80995, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord (.const ⟨96532711579, 274877906944⟩)), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨263733185431, 1099511627776⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨45195272537, 1099511627776⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some ((.coord (.const ⟨33521246375, 549755813888⟩)), .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 00, cell 5 (`ρ ∈ [6/5, 601/500]`, `Hstar ∈ [31935619/32000000, 1/1]`, 65 panels, max sharpened score ≤ 0.409689779 < 0.4097). -/
def prawitzN20S00C5 : PrawitzHCellSpec :=
  { hLo := ⟨31935619, 32000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨31935619, 32000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨11765, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨16979, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨2955, 137438953472⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31875, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨5219, 137438953472⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨53255, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨80995, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨96827430899, 274877906944⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨66328814191, 274877906944⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨23167198101, 549755813888⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨64128277261, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 00 certificate on `[6/5, 601/500]`. -/
def prawitzN20Strip00 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨6, 5⟩
    rhoHi := ⟨601, 500⟩
    betaHiLo := ⟨935619, 1000000⟩
    cells := [prawitzN20S00C0, prawitzN20S00C1, prawitzN20S00C2, prawitzN20S00C3, prawitzN20S00C4, prawitzN20S00C5] }

/-- Strip 01, cell 0 (`ρ ∈ [601/500, 301/250]`, `Hstar ∈ [935011/1000000, 1935011/2000000]`, 58 panels, max sharpened score ≤ 0.409579259 < 0.4097). -/
def prawitzN20S01C0 : PrawitzHCellSpec :=
  { hLo := ⟨935011, 1000000⟩
    hHi := ⟨1935011, 2000000⟩
    zetaLo := ⟨935011, 1000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨813, 68719476736⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4691, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨26111, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8797, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨40373, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨461372236329, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨253241441413, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨8136959917, 274877906944⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨43827439629, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨256753, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨256753, 409600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 01, cell 1 (`ρ ∈ [601/500, 301/250]`, `Hstar ∈ [1935011/2000000, 3935011/4000000]`, 60 panels, max sharpened score ≤ 0.409674764 < 0.4097). -/
def prawitzN20S01C1 : PrawitzHCellSpec :=
  { hLo := ⟨1935011, 2000000⟩
    hHi := ⟨3935011, 4000000⟩
    zetaLo := ⟨1935011, 2000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨813, 68719476736⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4691, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨26111, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8797, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨2879, 68719476736⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨29359, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨206506929667, 549755813888⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨43188040277, 1099511627776⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨255203, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨255203, 409600⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨6779, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6779, 8192⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 01, cell 2 (`ρ ∈ [601/500, 301/250]`, `Hstar ∈ [3935011/4000000, 7935011/8000000]`, 61 panels, max sharpened score ≤ 0.409672554 < 0.4097). -/
def prawitzN20S01C2 : PrawitzHCellSpec :=
  { hLo := ⟨3935011, 4000000⟩
    hHi := ⟨7935011, 8000000⟩
    zetaLo := ⟨3935011, 4000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨813, 68719476736⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4691, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨26111, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8797, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨2879, 68719476736⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨29359, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨189115353477, 549755813888⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨257961942875, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨11075381299, 274877906944⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨63607, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨63607, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 01, cell 3 (`ρ ∈ [601/500, 301/250]`, `Hstar ∈ [7935011/8000000, 15935011/16000000]`, 60 panels, max sharpened score ≤ 0.409649870 < 0.4097). -/
def prawitzN20S01C3 : PrawitzHCellSpec :=
  { hLo := ⟨7935011, 8000000⟩
    hHi := ⟨15935011, 16000000⟩
    zetaLo := ⟨7935011, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12095, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17477, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨6091, 274877906944⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8225, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨10791, 274877906944⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨55155, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨61391, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord (.const ⟨193390540209, 549755813888⟩)), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨132242315127, 549755813888⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨45997752669, 1099511627776⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some ((.coord (.const ⟨33521246375, 549755813888⟩)), .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 01, cell 4 (`ρ ∈ [601/500, 301/250]`, `Hstar ∈ [15935011/16000000, 1/1]`, 67 panels, max sharpened score ≤ 0.409686338 < 0.4097). -/
def prawitzN20S01C4 : PrawitzHCellSpec :=
  { hLo := ⟨15935011, 16000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨15935011, 16000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12095, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17477, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨6091, 274877906944⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8225, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨10791, 274877906944⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨55155, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨80995, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨111343, 409600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨111343, 409600⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨387957401099, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨266064054207, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨47139637111, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨64128277261, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 01 certificate on `[601/500, 301/250]`. -/
def prawitzN20Strip01 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨601, 500⟩
    rhoHi := ⟨301, 250⟩
    betaHiLo := ⟨935011, 1000000⟩
    cells := [prawitzN20S01C0, prawitzN20S01C1, prawitzN20S01C2, prawitzN20S01C3, prawitzN20S01C4] }

/-- Strip 02, cell 0 (`ρ ∈ [301/250, 603/500]`, `Hstar ∈ [934403/1000000, 1934403/2000000]`, 56 panels, max sharpened score ≤ 0.409576876 < 0.4097). -/
def prawitzN20S02C0 : PrawitzHCellSpec :=
  { hLo := ⟨934403, 1000000⟩
    hHi := ⟨1934403, 2000000⟩
    zetaLo := ⟨934403, 1000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨13369, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨19309, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨47891, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨83181, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨23459544351, 68719476736⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨8293443013, 274877906944⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨43827439629, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨256753, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨256753, 409600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 02, cell 1 (`ρ ∈ [301/250, 603/500]`, `Hstar ∈ [1934403/2000000, 3934403/4000000]`, 58 panels, max sharpened score ≤ 0.409614001 < 0.4097). -/
def prawitzN20S02C1 : PrawitzHCellSpec :=
  { hLo := ⟨1934403, 2000000⟩
    hHi := ⟨3934403, 4000000⟩
    zetaLo := ⟨1934403, 2000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨13369, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨19309, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨47891, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨83181, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨206987690265, 549755813888⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨5498073317, 137438953472⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨255203, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨255203, 409600⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3387, 4096⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 02, cell 2 (`ρ ∈ [301/250, 603/500]`, `Hstar ∈ [3934403/4000000, 7934403/8000000]`, 59 panels, max sharpened score ≤ 0.409690049 < 0.4097). -/
def prawitzN20S02C2 : PrawitzHCellSpec :=
  { hLo := ⟨3934403, 4000000⟩
    hHi := ⟨7934403, 8000000⟩
    zetaLo := ⟨3934403, 4000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨13369, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨19309, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨26905, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨36311, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨83181, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨51872571485, 137438953472⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨5637621087, 137438953472⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some ((.coord (.const ⟨68707108115, 1099511627776⟩)), .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 02, cell 3 (`ρ ∈ [301/250, 603/500]`, `Hstar ∈ [7934403/8000000, 15934403/16000000]`, 57 panels, max sharpened score ≤ 0.409685591 < 0.4097). -/
def prawitzN20S02C3 : PrawitzHCellSpec :=
  { hLo := ⟨7934403, 8000000⟩
    hHi := ⟨15934403, 16000000⟩
    zetaLo := ⟨7934403, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12429, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17981, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨44515, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨38783, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1925, 17179869184⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨212081102455, 549755813888⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨5850911825, 137438953472⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some ((.coord (.const ⟨33521246375, 549755813888⟩)), .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 02, cell 4 (`ρ ∈ [301/250, 603/500]`, `Hstar ∈ [15934403/16000000, 1/1]`, 63 panels, max sharpened score ≤ 0.409667633 < 0.4097). -/
def prawitzN20S02C4 : PrawitzHCellSpec :=
  { hLo := ⟨15934403, 16000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨15934403, 16000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨12429, 1099511627776⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17981, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨6275, 274877906944⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨16971, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨5575, 137438953472⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨57087, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨80995, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨48575702461, 137438953472⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨266813906825, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨47951814973, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨64128277261, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 02 certificate on `[301/250, 603/500]`. -/
def prawitzN20Strip02 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨301, 250⟩
    rhoHi := ⟨603, 500⟩
    betaHiLo := ⟨934403, 1000000⟩
    cells := [prawitzN20S02C0, prawitzN20S02C1, prawitzN20S02C2, prawitzN20S02C3, prawitzN20S02C4] }

/-- Strip 03, cell 0 (`ρ ∈ [603/500, 151/125]`, `Hstar ∈ [186759/200000, 386759/400000]`, 53 panels, max sharpened score ≤ 0.409668636 < 0.4097). -/
def prawitzN20S03C0 : PrawitzHCellSpec :=
  { hLo := ⟨186759, 200000⟩
    hHi := ⟨386759, 400000⟩
    zetaLo := ⟨186759, 200000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12631, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨3075, 68719476736⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨85653, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨376017649825, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨33805665949, 1099511627776⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨43827439629, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 03, cell 1 (`ρ ∈ [603/500, 151/125]`, `Hstar ∈ [386759/400000, 786759/800000]`, 57 panels, max sharpened score ≤ 0.409650049 < 0.4097). -/
def prawitzN20S03C1 : PrawitzHCellSpec :=
  { hLo := ⟨386759, 400000⟩
    hHi := ⟨786759, 800000⟩
    zetaLo := ⟨386759, 400000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1717, 137438953472⟩)) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9931, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨27711, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨9363, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨85653, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨137225, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨103984519247, 274877906944⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨45907561019, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3387, 4096⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 03, cell 2 (`ρ ∈ [603/500, 151/125]`, `Hstar ∈ [786759/800000, 1586759/1600000]`, 56 panels, max sharpened score ≤ 0.409653498 < 0.4097). -/
def prawitzN20S03C2 : PrawitzHCellSpec :=
  { hLo := ⟨786759, 800000⟩
    hHi := ⟨1586759, 1600000⟩
    zetaLo := ⟨786759, 800000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨18493, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨25847, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨34999, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨39927, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨127177, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨425115034769, 1099511627776⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨47623898331, 1099511627776⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some ((.coord (.const ⟨33521246375, 549755813888⟩)), .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 03, cell 3 (`ρ ∈ [603/500, 151/125]`, `Hstar ∈ [1586759/1600000, 3186759/3200000]`, 56 panels, max sharpened score ≤ 0.409654437 < 0.4097). -/
def prawitzN20S03C3 : PrawitzHCellSpec :=
  { hLo := ⟨1586759, 1600000⟩
    hHi := ⟨3186759, 3200000⟩
    zetaLo := ⟨1586759, 1600000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨18493, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨45725, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨39927, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨127177, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨426111462609, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨48770929787, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨64128277261, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 03, cell 4 (`ρ ∈ [603/500, 151/125]`, `Hstar ∈ [3186759/3200000, 1/1]`, 61 panels, max sharpened score ≤ 0.409661355 < 0.4097). -/
def prawitzN20S03C4 : PrawitzHCellSpec :=
  { hLo := ⟨3186759, 3200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨3186759, 3200000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨18493, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨25847, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨34999, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨46059, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨59053, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨127177, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨389254379363, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨267564814617, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨48770929787, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨64128277261, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 03 certificate on `[603/500, 151/125]`. -/
def prawitzN20Strip03 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨603, 500⟩
    rhoHi := ⟨151, 125⟩
    betaHiLo := ⟨186759, 200000⟩
    cells := [prawitzN20S03C0, prawitzN20S03C1, prawitzN20S03C2, prawitzN20S03C3, prawitzN20S03C4] }

/-- Strip 04, cell 0 (`ρ ∈ [151/125, 121/100]`, `Hstar ∈ [233297/250000, 483297/500000]`, 51 panels, max sharpened score ≤ 0.409691927 < 0.4097). -/
def prawitzN20S04C0 : PrawitzHCellSpec :=
  { hLo := ⟨233297, 250000⟩
    hHi := ⟨483297, 500000⟩
    zetaLo := ⟨233297, 250000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨5757, 549755813888⟩)) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12947, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨50527, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2755, 34359738368⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨70131, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨376683178487, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨34443521359, 1099511627776⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨43827439629, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 04, cell 1 (`ρ ∈ [151/125, 121/100]`, `Hstar ∈ [483297/500000, 983297/1000000]`, 56 panels, max sharpened score ≤ 0.409687716 < 0.4097). -/
def prawitzN20S04C1 : PrawitzHCellSpec :=
  { hLo := ⟨483297, 500000⟩
    hHi := ⟨983297, 1000000⟩
    zetaLo := ⟨483297, 500000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨20423, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨28529, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨19305, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2755, 34359738368⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨70131, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨208448342737, 549755813888⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨23360651083, 549755813888⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨509, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨509, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 04, cell 2 (`ρ ∈ [151/125, 121/100]`, `Hstar ∈ [983297/1000000, 1983297/2000000]`, 55 panels, max sharpened score ≤ 0.409677120 < 0.4097). -/
def prawitzN20S04C2 : PrawitzHCellSpec :=
  { hLo := ⟨983297, 1000000⟩
    hHi := ⟨1983297, 2000000⟩
    zetaLo := ⟨983297, 1000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4753, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨6651, 274877906944⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨36073, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨321, 4294967296⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨131217, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord (.const ⟨388735064891, 1099511627776⟩)), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨33343172347, 137438953472⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨15791, 25600⟩, smooth := some ((.coord (.const ⟨12111890965, 274877906944⟩)), .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some ((.coord (.const ⟨33521246375, 549755813888⟩)), .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 04, cell 3 (`ρ ∈ [151/125, 121/100]`, `Hstar ∈ [1983297/2000000, 1/1]`, 67 panels, max sharpened score ≤ 0.409676753 < 0.4097). -/
def prawitzN20S04C3 : PrawitzHCellSpec :=
  { hLo := ⟨1983297, 2000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨1983297, 2000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4753, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨6651, 274877906944⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨36073, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨47541, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨61051, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨80995, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨391073533247, 1099511627776⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨16868297845, 68719476736⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨50765336873, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some ((.coord (.const ⟨7659462301, 137438953472⟩)), .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 04 certificate on `[151/125, 121/100]`. -/
def prawitzN20Strip04 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨151, 125⟩
    rhoHi := ⟨121, 100⟩
    betaHiLo := ⟨233297, 250000⟩
    cells := [prawitzN20S04C0, prawitzN20S04C1, prawitzN20S04C2, prawitzN20S04C3] }

/-- Strip 05, cell 0 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [931673/1000000, 1931673/2000000]`, 60 panels, max sharpened score ≤ 0.409654036 < 0.4097). -/
def prawitzN20S05C0 : PrawitzHCellSpec :=
  { hLo := ⟨931673, 1000000⟩
    hHi := ⟨1931673, 2000000⟩
    zetaLo := ⟨931673, 1000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨21859, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30627, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨2599, 68719476736⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨23647, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨37863, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨148333, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨233107210579, 549755813888⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨9284854511, 274877906944⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨127989, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨127989, 204800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 1 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [1931673/2000000, 3931673/4000000]`, 67 panels, max sharpened score ≤ 0.409670345 < 0.4097). -/
def prawitzN20S05C1 : PrawitzHCellSpec :=
  { hLo := ⟨1931673, 2000000⟩
    hHi := ⟨3931673, 4000000⟩
    zetaLo := ⟨1931673, 2000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨21859, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30627, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨2599, 68719476736⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨54887, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨70603, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨90523, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨136831, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨95462254291, 274877906944⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨32766042297, 137438953472⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord (.const ⟨39349686113, 1099511627776⟩)), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨37234675077, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨63607, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨63607, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 05, cell 2 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [3931673/4000000, 7931673/8000000]`, 67 panels, max sharpened score ≤ 0.409641944 < 0.4097). -/
def prawitzN20S05C2 : PrawitzHCellSpec :=
  { hLo := ⟨3931673, 4000000⟩
    hHi := ⟨7931673, 8000000⟩
    zetaLo := ⟨3931673, 4000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨391529299277, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨270201301389, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨5256360395, 137438953472⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨8450751455, 274877906944⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨256753, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨256753, 409600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 3 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [7931673/8000000, 15931673/16000000]`, 67 panels, max sharpened score ≤ 0.409685062 < 0.4097). -/
def prawitzN20S05C3 : PrawitzHCellSpec :=
  { hLo := ⟨7931673, 8000000⟩
    hHi := ⟨15931673, 16000000⟩
    zetaLo := ⟨7931673, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98173173791, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨33971311043, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨43215411423, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨127989, 204800⟩, smooth := some ((.coord (.const ⟨1422135561, 34359738368⟩)), .exact) },
      { tL := ⟨127989, 204800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 4 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [15931673/16000000, 31931673/32000000]`, 67 panels, max sharpened score ≤ 0.409675841 < 0.4097). -/
def prawitzN20S05C4 : PrawitzHCellSpec :=
  { hLo := ⟨15931673, 16000000⟩
    hHi := ⟨31931673, 32000000⟩
    zetaLo := ⟨15931673, 16000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98173173791, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨33971311043, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨43215411423, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨127989, 204800⟩, smooth := some ((.coord (.const ⟨1422135561, 34359738368⟩)), .exact) },
      { tL := ⟨127989, 204800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 5 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [31931673/32000000, 63931673/64000000]`, 66 panels, max sharpened score ≤ 0.409680574 < 0.4097). -/
def prawitzN20S05C5 : PrawitzHCellSpec :=
  { hLo := ⟨31931673, 32000000⟩
    hHi := ⟨63931673, 64000000⟩
    zetaLo := ⟨31931673, 32000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98173173791, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨33971311043, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨52866030991, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some ((.coord (.const ⟨7659462301, 137438953472⟩)), .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 6 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [63931673/64000000, 127931673/128000000]`, 66 panels, max sharpened score ≤ 0.409680143 < 0.4097). -/
def prawitzN20S05C6 : PrawitzHCellSpec :=
  { hLo := ⟨63931673, 64000000⟩
    hHi := ⟨127931673, 128000000⟩
    zetaLo := ⟨63931673, 64000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98173173791, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨33971311043, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨52866030991, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some ((.coord (.const ⟨7659462301, 137438953472⟩)), .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 05, cell 7 (`ρ ∈ [121/100, 243/200]`, `Hstar ∈ [127931673/128000000, 1/1]`, 69 panels, max sharpened score ≤ 0.409680101 < 0.4097). -/
def prawitzN20S05C7 : PrawitzHCellSpec :=
  { hLo := ⟨127931673, 128000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨127931673, 128000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨3607, 358400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3607, 358400⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5085, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨14273, 549755813888⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨38829, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨51351, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨33097, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨20835, 274877906944⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98173173791, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨33971311043, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨52866030991, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some ((.coord (.const ⟨7659462301, 137438953472⟩)), .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨6525, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6525, 8192⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1663, 2048⟩, tR := ⟨6779, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6779, 8192⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 05 certificate on `[121/100, 243/200]`. -/
def prawitzN20Strip05 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨121, 100⟩
    rhoHi := ⟨243, 200⟩
    betaHiLo := ⟨931673, 1000000⟩
    cells := [prawitzN20S05C0, prawitzN20S05C1, prawitzN20S05C2, prawitzN20S05C3, prawitzN20S05C4, prawitzN20S05C5, prawitzN20S05C6, prawitzN20S05C7] }

/-- Strip 06, cell 0 (`ρ ∈ [243/200, 61/50]`, `Hstar ∈ [465081/500000, 965081/1000000]`, 57 panels, max sharpened score ≤ 0.409669115 < 0.4097). -/
def prawitzN20S06C0 : PrawitzHCellSpec :=
  { hLo := ⟨465081, 500000⟩
    hHi := ⟨965081, 1000000⟩
    zetaLo := ⟨465081, 500000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨1459, 68719476736⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨57425, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨50621, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨163071, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨148333, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨382338118995, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord (.const ⟨19955685763, 549755813888⟩)), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 06, cell 1 (`ρ ∈ [243/200, 61/50]`, `Hstar ∈ [965081/1000000, 1965081/2000000]`, 60 panels, max sharpened score ≤ 0.409657944 < 0.4097). -/
def prawitzN20S06C1 : PrawitzHCellSpec :=
  { hLo := ⟨965081, 1000000⟩
    hHi := ⟨1965081, 2000000⟩
    zetaLo := ⟨965081, 1000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30557, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨20843, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨23571, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨38091, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨393158300219, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨136046210017, 549755813888⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨10941367177, 274877906944⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨8450751455, 274877906944⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 06, cell 2 (`ρ ∈ [243/200, 61/50]`, `Hstar ∈ [1965081/2000000, 3965081/4000000]`, 61 panels, max sharpened score ≤ 0.409670344 < 0.4097). -/
def prawitzN20S06C2 : PrawitzHCellSpec :=
  { hLo := ⟨1965081, 2000000⟩
    hHi := ⟨3965081, 4000000⟩
    zetaLo := ⟨1965081, 2000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30557, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨20843, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨55307, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨71545, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨38091, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨98578800517, 274877906944⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨136827360239, 549755813888⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨3438082019, 68719476736⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 06, cell 3 (`ρ ∈ [243/200, 61/50]`, `Hstar ∈ [3965081/4000000, 7965081/8000000]`, 62 panels, max sharpened score ≤ 0.409673734 < 0.4097). -/
def prawitzN20S06C3 : PrawitzHCellSpec :=
  { hLo := ⟨3965081, 4000000⟩
    hHi := ⟨7965081, 8000000⟩
    zetaLo := ⟨3965081, 4000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30557, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨20843, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨55307, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨71545, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨38091, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨197736670571, 549755813888⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨275221555329, 1099511627776⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨28102998139, 549755813888⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some ((.coord (.const ⟨58485048345, 1099511627776⟩)), .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨6779, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6779, 8192⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨511, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨511, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 06, cell 4 (`ρ ∈ [243/200, 61/50]`, `Hstar ∈ [7965081/8000000, 1/1]`, 69 panels, max sharpened score ≤ 0.409693808 < 0.4097). -/
def prawitzN20S06C4 : PrawitzHCellSpec :=
  { hLo := ⟨7965081, 8000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨7965081, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨30557, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨20843, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨55307, 1099511627776⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨71545, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨11303, 137438953472⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨197736670571, 549755813888⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨275221555329, 1099511627776⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord (.const ⟨46130620223, 1099511627776⟩)), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨255203, 409600⟩, smooth := some ((.coord (.const ⟨43161545619, 1099511627776⟩)), .exact) },
      { tL := ⟨255203, 409600⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨3261, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3261, 4096⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨831, 1024⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3387, 4096⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 06 certificate on `[243/200, 61/50]`. -/
def prawitzN20Strip06 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨243, 200⟩
    rhoHi := ⟨61, 50⟩
    betaHiLo := ⟨465081, 500000⟩
    cells := [prawitzN20S06C0, prawitzN20S06C1, prawitzN20S06C2, prawitzN20S06C3, prawitzN20S06C4] }

/-- Strip 07, cell 0 (`ρ ∈ [61/50, 49/40]`, `Hstar ∈ [464327/500000, 964327/1000000]`, 54 panels, max sharpened score ≤ 0.409527867 < 0.4097). -/
def prawitzN20S07C0 : PrawitzHCellSpec :=
  { hLo := ⟨464327, 500000⟩
    hHi := ⟨964327, 1000000⟩
    zetaLo := ⟨464327, 500000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨30883, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨61039, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨54061, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨175119, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨148333, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨383998657633, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord (.const ⟨41624205513, 1099511627776⟩)), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 07, cell 1 (`ρ ∈ [61/50, 49/40]`, `Hstar ∈ [964327/1000000, 1964327/2000000]`, 55 panels, max sharpened score ≤ 0.409659756 < 0.4097). -/
def prawitzN20S07C1 : PrawitzHCellSpec :=
  { hLo := ⟨964327, 1000000⟩
    hHi := ⟨1964327, 2000000⟩
    zetaLo := ⟨964327, 1000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨28333, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨50325, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨81765, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨98697670737, 274877906944⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨17124383345, 68719476736⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨1422322331, 34359738368⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨8450751455, 274877906944⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 07, cell 2 (`ρ ∈ [61/50, 49/40]`, `Hstar ∈ [1964327/2000000, 3964327/4000000]`, 58 panels, max sharpened score ≤ 0.409583214 < 0.4097). -/
def prawitzN20S07C2 : PrawitzHCellSpec :=
  { hLo := ⟨1964327, 2000000⟩
    hHi := ⟨3964327, 4000000⟩
    zetaLo := ⟨1964327, 2000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨32635, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨44645, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨50325, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨81765, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨397092667771, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨277105308617, 1099511627776⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨58395360913, 1099511627776⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 07, cell 3 (`ρ ∈ [61/50, 49/40]`, `Hstar ∈ [3964327/4000000, 7964327/8000000]`, 57 panels, max sharpened score ≤ 0.409661293 < 0.4097). -/
def prawitzN20S07C3 : PrawitzHCellSpec :=
  { hLo := ⟨3964327, 4000000⟩
    hHi := ⟨7964327, 8000000⟩
    zetaLo := ⟨3964327, 4000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨28333, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨50325, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨81765, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨397092667771, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨277105308617, 1099511627776⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨58395360913, 1099511627776⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some ((.coord (.const ⟨58485048345, 1099511627776⟩)), .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 07, cell 4 (`ρ ∈ [61/50, 49/40]`, `Hstar ∈ [7964327/8000000, 1/1]`, 64 panels, max sharpened score ≤ 0.409665117 < 0.4097). -/
def prawitzN20S07C4 : PrawitzHCellSpec :=
  { hLo := ⟨7964327, 8000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨7964327, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨32635, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨44645, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨29705, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨4819, 68719476736⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨48899, 549755813888⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨122439, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨264267, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨24890344611, 68719476736⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨278669654505, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨59614147481, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some ((.coord (.const ⟨27878306137, 549755813888⟩)), .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨509, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨509, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 07 certificate on `[61/50, 49/40]`. -/
def prawitzN20Strip07 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨61, 50⟩
    rhoHi := ⟨49, 40⟩
    betaHiLo := ⟨464327, 500000⟩
    cells := [prawitzN20S07C0, prawitzN20S07C1, prawitzN20S07C2, prawitzN20S07C3, prawitzN20S07C4] }

/-- Strip 08, cell 0 (`ρ ∈ [49/40, 123/100]`, `Hstar ∈ [927149/1000000, 1927149/2000000]`, 50 panels, max sharpened score ≤ 0.409690088 < 0.4097). -/
def prawitzN20S08C0 : PrawitzHCellSpec :=
  { hLo := ⟨927149, 1000000⟩
    hHi := ⟨1927149, 2000000⟩
    zetaLo := ⟨927149, 1000000⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨7155, 549755813888⟩)) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨32643, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨16191, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨28807, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨187597, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨147653, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨148333, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨386810835563, 1099511627776⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord (.const ⟨44513538203, 1099511627776⟩)), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 08, cell 1 (`ρ ∈ [49/40, 123/100]`, `Hstar ∈ [1927149/2000000, 3927149/4000000]`, 52 panels, max sharpened score ≤ 0.409687929 < 0.4097). -/
def prawitzN20S08C1 : PrawitzHCellSpec :=
  { hLo := ⟨1927149, 2000000⟩
    hHi := ⟨3927149, 4000000⟩
    zetaLo := ⟨1927149, 2000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨7557, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨15027, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨13403, 137438953472⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨175091, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨265335, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨437547794001, 1099511627776⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨12121174111, 274877906944⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨15923002931, 549755813888⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 08, cell 2 (`ρ ∈ [49/40, 123/100]`, `Hstar ∈ [3927149/4000000, 7927149/8000000]`, 54 panels, max sharpened score ≤ 0.409669548 < 0.4097). -/
def prawitzN20S08C2 : PrawitzHCellSpec :=
  { hLo := ⟨3927149, 4000000⟩
    hHi := ⟨7927149, 8000000⟩
    zetaLo := ⟨3927149, 4000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨15027, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨13403, 137438953472⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨175091, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨265335, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord (.const ⟨398715302921, 1099511627776⟩)), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨139497743305, 549755813888⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨30313277687, 549755813888⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 08, cell 3 (`ρ ∈ [49/40, 123/100]`, `Hstar ∈ [7927149/8000000, 1/1]`, 68 panels, max sharpened score ≤ 0.409629187 < 0.4097). -/
def prawitzN20S08C3 : PrawitzHCellSpec :=
  { hLo := ⟨7927149, 8000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨7927149, 8000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨34783, 1099511627776⟩)) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨47705, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨15915, 274877906944⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨82871, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨105461, 1099511627776⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨131427, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨181295, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨32931, 137438953472⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11599, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11599, 40960⟩, tR := ⟨31371, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31371, 102400⟩, tR := ⟨67489, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67489, 204800⟩, tR := ⟨18059, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18059, 51200⟩, tR := ⟨8173, 20480⟩, smooth := some ((.coord (.const ⟨401009111055, 1099511627776⟩)), .exact) },
      { tL := ⟨8173, 20480⟩, tR := ⟨11403, 25600⟩, smooth := some ((.coord (.const ⟨141057234111, 549755813888⟩)), .exact) },
      { tL := ⟨11403, 25600⟩, tR := ⟨27553, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27553, 51200⟩, tR := ⟨59853, 102400⟩, smooth := some ((.coord (.const ⟨6520353137, 137438953472⟩)), .exact) },
      { tL := ⟨59853, 102400⟩, tR := ⟨124453, 204800⟩, smooth := some ((.coord (.const ⟨6579557529, 274877906944⟩)), .exact) },
      { tL := ⟨124453, 204800⟩, tR := ⟨323, 512⟩, smooth := some ((.coord (.const ⟨53090668415, 1099511627776⟩)), .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1691, 2048⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨251, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨251, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 08 certificate on `[49/40, 123/100]`. -/
def prawitzN20Strip08 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨49, 40⟩
    rhoHi := ⟨123, 100⟩
    betaHiLo := ⟨927149, 1000000⟩
    cells := [prawitzN20S08C0, prawitzN20S08C1, prawitzN20S08C2, prawitzN20S08C3] }

/-- Strip 09, cell 0 (`ρ ∈ [123/100, 247/200]`, `Hstar ∈ [57853/62500, 120353/125000]`, 47 panels, max sharpened score ≤ 0.409650997 < 0.4097). -/
def prawitzN20S09C0 : PrawitzHCellSpec :=
  { hLo := ⟨57853, 62500⟩
    hHi := ⟨120353, 125000⟩
    zetaLo := ⟨57853, 62500⟩
    c := ⟨72, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, (.const ⟨753, 549755813888⟩)) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, (.const ⟨5453, 1099511627776⟩)) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨15057, 1099511627776⟩)) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨8613, 274877906944⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨68599, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨122561, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨25063, 137438953472⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨2379, 8589934592⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨148333, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨388471892727, 1099511627776⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord (.const ⟨5788193461, 137438953472⟩)), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 09, cell 1 (`ρ ∈ [123/100, 247/200]`, `Hstar ∈ [120353/125000, 245353/250000]`, 50 panels, max sharpened score ≤ 0.409696170 < 0.4097). -/
def prawitzN20S09C1 : PrawitzHCellSpec :=
  { hLo := ⟨120353, 125000⟩
    hHi := ⟨245353, 250000⟩
    zetaLo := ⟨120353, 125000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, (.const ⟨5031, 1099511627776⟩)) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨13913, 1099511627776⟩)) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31897, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31825, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨114005, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨187047, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨285023, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord (.const ⟨440867676751, 1099511627776⟩)), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord (.const ⟨6440155657, 137438953472⟩)), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨29946103015, 1099511627776⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨7795, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7795, 8192⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 09, cell 2 (`ρ ∈ [123/100, 247/200]`, `Hstar ∈ [245353/250000, 495353/500000]`, 51 panels, max sharpened score ≤ 0.409654643 < 0.4097). -/
def prawitzN20S09C2 : PrawitzHCellSpec :=
  { hLo := ⟨245353, 250000⟩
    hHi := ⟨495353, 500000⟩
    zetaLo := ⟨245353, 250000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31897, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31825, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨114005, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨187047, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨285023, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨441799270449, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨64122754361, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 09, cell 3 (`ρ ∈ [123/100, 247/200]`, `Hstar ∈ [495353/500000, 1/1]`, 60 panels, max sharpened score ≤ 0.409647054 < 0.4097). -/
def prawitzN20S09C3 : PrawitzHCellSpec :=
  { hLo := ⟨495353, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨495353, 500000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨2959, 68719476736⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨15861, 274877906944⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨82967, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨87135, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨133215, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨474569, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨205621076101, 549755813888⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨145350481103, 549755813888⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨16852540397, 274877906944⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some ((.coord (.const ⟨51509207747, 1099511627776⟩)), .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 09 certificate on `[123/100, 247/200]`. -/
def prawitzN20Strip09 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨123, 100⟩
    rhoHi := ⟨247, 200⟩
    betaHiLo := ⟨57853, 62500⟩
    cells := [prawitzN20S09C0, prawitzN20S09C1, prawitzN20S09C2, prawitzN20S09C3] }

/-- Strip 10, cell 0 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [184531/200000, 384531/400000]`, 54 panels, max sharpened score ≤ 0.409654409 < 0.4097). -/
def prawitzN20S10C0 : PrawitzHCellSpec :=
  { hLo := ⟨184531, 200000⟩
    hHi := ⟨384531, 400000⟩
    zetaLo := ⟨184531, 200000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨555, 8589934592⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨128193, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨106071, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨163257, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨401354031743, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨52852301487, 1099511627776⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 10, cell 1 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [384531/400000, 784531/800000]`, 62 panels, max sharpened score ≤ 0.409612462 < 0.4097). -/
def prawitzN20S10C1 : PrawitzHCellSpec :=
  { hLo := ⟨384531, 400000⟩
    hHi := ⟨784531, 800000⟩
    zetaLo := ⟨384531, 400000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨38645, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨50709, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨106071, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨163257, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨531063, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord (.const ⟨404729465733, 1099511627776⟩)), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨286240061843, 1099511627776⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord (.const ⟨56522688593, 1099511627776⟩)), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨28103459047, 1099511627776⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 10, cell 2 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [784531/800000, 1584531/1600000]`, 64 panels, max sharpened score ≤ 0.409667299 < 0.4097). -/
def prawitzN20S10C2 : PrawitzHCellSpec :=
  { hLo := ⟨784531, 800000⟩
    hHi := ⟨1584531, 1600000⟩
    zetaLo := ⟨784531, 800000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨35993, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨94607, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨60823, 549755813888⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨76651, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨23705, 137438953472⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨235401, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨474569, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨414444947461, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨294466169859, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨29829799947, 549755813888⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord (.const ⟨25051079557, 1099511627776⟩)), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 10, cell 3 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [1584531/1600000, 3184531/3200000]`, 63 panels, max sharpened score ≤ 0.409693220 < 0.4097). -/
def prawitzN20S10C3 : PrawitzHCellSpec :=
  { hLo := ⟨1584531, 1600000⟩
    hHi := ⟨3184531, 3200000⟩
    zetaLo := ⟨1584531, 1600000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨35993, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨94607, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨60823, 549755813888⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨76651, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨152431, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨474569, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨414444947461, 1099511627776⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨294466169859, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨29829799947, 549755813888⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨256753, 409600⟩, smooth := some ((.coord (.const ⟨9300665027, 274877906944⟩)), .exact) },
      { tL := ⟨256753, 409600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 10, cell 4 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [3184531/3200000, 6384531/6400000]`, 64 panels, max sharpened score ≤ 0.409691001 < 0.4097). -/
def prawitzN20S10C4 : PrawitzHCellSpec :=
  { hLo := ⟨3184531, 3200000⟩
    hHi := ⟨6384531, 6400000⟩
    zetaLo := ⟨3184531, 3200000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨35993, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨94607, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨60823, 549755813888⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨76651, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨152431, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨474569, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨415566365097, 1099511627776⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨37000694937, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨60946327965, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨127989, 204800⟩, smooth := some ((.coord (.const ⟨35107814903, 1099511627776⟩)), .exact) },
      { tL := ⟨127989, 204800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 10, cell 5 (`ρ ∈ [247/200, 249/200]`, `Hstar ∈ [6384531/6400000, 1/1]`, 68 panels, max sharpened score ≤ 0.409695433 < 0.4097). -/
def prawitzN20S10C5 : PrawitzHCellSpec :=
  { hLo := ⟨6384531, 6400000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨6384531, 6400000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨35993, 549755813888⟩)) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨94607, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨60823, 549755813888⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨76651, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨23705, 137438953472⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨235401, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, (.const ⟨168151, 549755813888⟩)) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9577, 89600⟩, tR := ⟨19961, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19961, 179200⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨415566365097, 1099511627776⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨37000694937, 137438953472⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨60946327965, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨127989, 204800⟩, smooth := some ((.coord (.const ⟨35107814903, 1099511627776⟩)), .exact) },
      { tL := ⟨127989, 204800⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 10 certificate on `[247/200, 249/200]`. -/
def prawitzN20Strip10 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨247, 200⟩
    rhoHi := ⟨249, 200⟩
    betaHiLo := ⟨184531, 200000⟩
    cells := [prawitzN20S10C0, prawitzN20S10C1, prawitzN20S10C2, prawitzN20S10C3, prawitzN20S10C4, prawitzN20S10C5] }

/-- Strip 11, cell 0 (`ρ ∈ [249/200, 251/200]`, `Hstar ∈ [229919/250000, 479919/500000]`, 48 panels, max sharpened score ≤ 0.409646311 < 0.4097). -/
def prawitzN20S11C0 : PrawitzHCellSpec :=
  { hLo := ⟨229919, 250000⟩
    hHi := ⟨479919, 500000⟩
    zetaLo := ⟨229919, 250000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨2105, 137438953472⟩)) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨39023, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨78835, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨35803, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨238817, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨46353, 137438953472⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨541557, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨202883205021, 549755813888⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨57940248771, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 11, cell 1 (`ρ ∈ [249/200, 251/200]`, `Hstar ∈ [479919/500000, 979919/1000000]`, 53 panels, max sharpened score ≤ 0.409670598 < 0.4097). -/
def prawitzN20S11C1 : PrawitzHCellSpec :=
  { hLo := ⟨479919, 500000⟩
    hHi := ⟨979919, 1000000⟩
    zetaLo := ⟨479919, 500000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨8663, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨18031, 549755813888⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨2281, 34359738368⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨132885, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨222139, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨345883, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨506729, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord (.const ⟨208830083117, 549755813888⟩)), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord (.const ⟨298255604669, 1099511627776⟩)), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord (.const ⟨15899445759, 274877906944⟩)), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 11, cell 2 (`ρ ∈ [249/200, 251/200]`, `Hstar ∈ [979919/1000000, 1979919/2000000]`, 54 panels, max sharpened score ≤ 0.409682714 < 0.4097). -/
def prawitzN20S11C2 : PrawitzHCellSpec :=
  { hLo := ⟨979919, 1000000⟩
    hHi := ⟨1979919, 2000000⟩
    zetaLo := ⟨979919, 1000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨8663, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨132885, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨222139, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨345883, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨506729, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord (.const ⟨418768323305, 1099511627776⟩)), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨149890029397, 549755813888⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨32445567031, 549755813888⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨23388814971, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 11, cell 3 (`ρ ∈ [249/200, 251/200]`, `Hstar ∈ [1979919/2000000, 1/1]`, 71 panels, max sharpened score ≤ 0.409679298 < 0.4097). -/
def prawitzN20S11C3 : PrawitzHCellSpec :=
  { hLo := ⟨1979919, 2000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨1979919, 2000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨26753, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨17281, 137438953472⟩)) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨43779, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨217819, 1099511627776⟩)) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨133197, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, (.const ⟨168151, 549755813888⟩)) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨472995, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨19961, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19961, 179200⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨151420757875, 549755813888⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨63607, 102400⟩, smooth := some ((.coord (.const ⟨15548314489, 549755813888⟩)), .exact) },
      { tL := ⟨63607, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨509, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨509, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 11 certificate on `[249/200, 251/200]`. -/
def prawitzN20Strip11 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨249, 200⟩
    rhoHi := ⟨251, 200⟩
    betaHiLo := ⟨229919, 250000⟩
    cells := [prawitzN20S11C0, prawitzN20S11C1, prawitzN20S11C2, prawitzN20S11C3] }

/-- Strip 12, cell 0 (`ρ ∈ [251/200, 253/200]`, `Hstar ∈ [916711/1000000, 1916711/2000000]`, 44 panels, max sharpened score ≤ 0.409600429 < 0.4097). -/
def prawitzN20S12C0 : PrawitzHCellSpec :=
  { hLo := ⟨916711, 1000000⟩
    hHi := ⟨1916711, 2000000⟩
    zetaLo := ⟨916711, 1000000⟩
    c := ⟨71, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨159, 549755813888⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨42855, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨21759, 274877906944⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨159063, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨267071, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨417951, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨615895, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨503733, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨454931, 274877906944⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord (.const ⟨64451785189, 1099511627776⟩)), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 12, cell 1 (`ρ ∈ [251/200, 253/200]`, `Hstar ∈ [1916711/2000000, 3916711/4000000]`, 48 panels, max sharpened score ≤ 0.409532246 < 0.4097). -/
def prawitzN20S12C1 : PrawitzHCellSpec :=
  { hLo := ⟨1916711, 2000000⟩
    hHi := ⟨3916711, 4000000⟩
    zetaLo := ⟨1916711, 2000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4949, 137438953472⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨80553, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨36879, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨248249, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨97373, 274877906944⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨143905, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨303578471035, 1099511627776⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord (.const ⟨68959634009, 1099511627776⟩)), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 12, cell 2 (`ρ ∈ [251/200, 253/200]`, `Hstar ∈ [3916711/4000000, 7916711/8000000]`, 50 panels, max sharpened score ≤ 0.409683927 < 0.4097). -/
def prawitzN20S12C2 : PrawitzHCellSpec :=
  { hLo := ⟨3916711, 4000000⟩
    hHi := ⟨7916711, 8000000⟩
    zetaLo := ⟨3916711, 4000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4949, 137438953472⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨80553, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨36879, 274877906944⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨248249, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨97373, 274877906944⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨143905, 274877906944⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨56279, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord (.const ⟨153304692573, 549755813888⟩)), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some ((.coord (.const ⟨6113176503, 274877906944⟩)), .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 12, cell 3 (`ρ ∈ [251/200, 253/200]`, `Hstar ∈ [7916711/8000000, 1/1]`, 58 panels, max sharpened score ≤ 0.409679825 < 0.4097). -/
def prawitzN20S12C3 : PrawitzHCellSpec :=
  { hLo := ⟨7916711, 8000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨7916711, 8000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨230457, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨177, 536870912⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨67157, 137438953472⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨803501, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1451915, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord (.const ⟨313484739959, 1099511627776⟩)), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨7591, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨32191, 51200⟩, smooth := some ((.coord (.const ⟨29945493993, 1099511627776⟩)), .exact) },
      { tL := ⟨32191, 51200⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 12 certificate on `[251/200, 253/200]`. -/
def prawitzN20Strip12 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨251, 200⟩
    rhoHi := ⟨253, 200⟩
    betaHiLo := ⟨916711, 1000000⟩
    cells := [prawitzN20S12C0, prawitzN20S12C1, prawitzN20S12C2, prawitzN20S12C3] }

/-- Strip 13, cell 0 (`ρ ∈ [253/200, 51/40]`, `Hstar ∈ [913759/1000000, 1913759/2000000]`, 42 panels, max sharpened score ≤ 0.409189259 < 0.4097). -/
def prawitzN20S13C0 : PrawitzHCellSpec :=
  { hLo := ⟨913759, 1000000⟩
    hHi := ⟨1913759, 2000000⟩
    zetaLo := ⟨913759, 1000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨79, 274877906944⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨43287, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨11061, 137438953472⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨81455, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨275809, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨435689, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨648901, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨57383, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2817283, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨7669043, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨6373, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6373, 12800⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨7591, 12800⟩, smooth := some ((.coord (.const ⟨70569304967, 1099511627776⟩)), .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨15791, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 13, cell 1 (`ρ ∈ [253/200, 51/40]`, `Hstar ∈ [1913759/2000000, 3913759/4000000]`, 44 panels, max sharpened score ≤ 0.409644879 < 0.4097). -/
def prawitzN20S13C1 : PrawitzHCellSpec :=
  { hLo := ⟨1913759, 2000000⟩
    hHi := ⟨3913759, 4000000⟩
    zetaLo := ⟨1913759, 2000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨43287, 1099511627776⟩)) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨11061, 137438953472⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨81455, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨275809, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨435689, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨648901, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨57383, 68719476736⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1626793, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2817283, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨7669043, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord (.const ⟨351507681967, 1099511627776⟩)), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 13, cell 2 (`ρ ∈ [253/200, 51/40]`, `Hstar ∈ [3913759/4000000, 1/1]`, 62 panels, max sharpened score ≤ 0.409669853 < 0.4097). -/
def prawitzN20S13C2 : PrawitzHCellSpec :=
  { hLo := ⟨3913759, 4000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨3913759, 4000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨255885, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨101293, 274877906944⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨605045, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨19961, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨9143, 17179869184⟩)) },
      { tL := ⟨19961, 179200⟩, tR := ⟨863, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨543121, 549755813888⟩)) },
      { tL := ⟨863, 7168⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨628747, 274877906944⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord (.const ⟨320258199511, 1099511627776⟩)), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some ((.coord (.const ⟨30186918965, 1099511627776⟩)), .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 13 certificate on `[253/200, 51/40]`. -/
def prawitzN20Strip13 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨253, 200⟩
    rhoHi := ⟨51, 40⟩
    betaHiLo := ⟨913759, 1000000⟩
    cells := [prawitzN20S13C0, prawitzN20S13C1, prawitzN20S13C2] }

/-- Strip 14, cell 0 (`ρ ∈ [51/40, 257/200]`, `Hstar ∈ [910821/1000000, 1910821/2000000]`, 41 panels, max sharpened score ≤ 0.409668609 < 0.4097). -/
def prawitzN20S14C0 : PrawitzHCellSpec :=
  { hLo := ⟨910821, 1000000⟩
    hHi := ⟨1910821, 2000000⟩
    zetaLo := ⟨910821, 1000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨339, 1099511627776⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨48397, 549755813888⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨179069, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨304819, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨484475, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨726571, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1036133, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2848311, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨7669043, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 14, cell 1 (`ρ ∈ [51/40, 257/200]`, `Hstar ∈ [1910821/2000000, 3910821/4000000]`, 42 panels, max sharpened score ≤ 0.409216655 < 0.4097). -/
def prawitzN20S14C1 : PrawitzHCellSpec :=
  { hLo := ⟨1910821, 2000000⟩
    hHi := ⟨3910821, 4000000⟩
    zetaLo := ⟨1910821, 2000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨39, 137438953472⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨89413, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨165711, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨70661, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨225111, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨676859, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨483941, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1451915, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨628747, 274877906944⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨6847711, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4120539, 274877906944⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨6373, 12800⟩, smooth := some ((.coord (.const ⟨182816188689, 549755813888⟩)), .exact) },
      { tL := ⟨6373, 12800⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨7591, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨15791, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 14, cell 2 (`ρ ∈ [51/40, 257/200]`, `Hstar ∈ [3910821/4000000, 1/1]`, 55 panels, max sharpened score ≤ 0.409690101 < 0.4097). -/
def prawitzN20S14C2 : PrawitzHCellSpec :=
  { hLo := ⟨3910821, 4000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨3910821, 4000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨89413, 1099511627776⟩)) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨165711, 1099511627776⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨70661, 274877906944⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨225111, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨676859, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨483941, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1451915, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨628747, 274877906944⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some ((.coord (.const ⟨8554868393, 274877906944⟩)), .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 14 certificate on `[51/40, 257/200]`. -/
def prawitzN20Strip14 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨51, 40⟩
    rhoHi := ⟨257, 200⟩
    betaHiLo := ⟨910821, 1000000⟩
    cells := [prawitzN20S14C0, prawitzN20S14C1, prawitzN20S14C2] }

/-- Strip 15, cell 0 (`ρ ∈ [257/200, 261/200]`, `Hstar ∈ [904983/1000000, 1904983/2000000]`, 47 panels, max sharpened score ≤ 0.409455776 < 0.4097). -/
def prawitzN20S15C0 : PrawitzHCellSpec :=
  { hLo := ⟨904983, 1000000⟩
    hHi := ⟨1904983, 2000000⟩
    zetaLo := ⟨904983, 1000000⟩
    c := ⟨14, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨3, 549755813888⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨195, 549755813888⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨106839, 549755813888⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨45899, 137438953472⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨589811, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨111885, 137438953472⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1293539, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨223853, 137438953472⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2817283, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1175607, 274877906944⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨28821, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28821, 51200⟩, tR := ⟨15007, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 15, cell 1 (`ρ ∈ [257/200, 261/200]`, `Hstar ∈ [1904983/2000000, 3904983/4000000]`, 53 panels, max sharpened score ≤ 0.409645730 < 0.4097). -/
def prawitzN20S15C1 : PrawitzHCellSpec :=
  { hLo := ⟨1904983, 2000000⟩
    hHi := ⟨3904983, 4000000⟩
    zetaLo := ⟨1904983, 2000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨24699, 137438953472⟩)) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨340153, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨273723, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨832567, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨301509, 274877906944⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1674029, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨628747, 274877906944⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨524857, 137438953472⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨7033, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7033, 8192⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨7287, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7287, 8192⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨7541, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7541, 8192⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 15, cell 2 (`ρ ∈ [257/200, 261/200]`, `Hstar ∈ [3904983/4000000, 7904983/8000000]`, 58 panels, max sharpened score ≤ 0.409673699 < 0.4097). -/
def prawitzN20S15C2 : PrawitzHCellSpec :=
  { hLo := ⟨3904983, 4000000⟩
    hHi := ⟨7904983, 8000000⟩
    zetaLo := ⟨3904983, 4000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨340153, 1099511627776⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨273723, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨832567, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨301509, 274877906944⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1674029, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨628747, 274877906944⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨524857, 137438953472⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 15, cell 3 (`ρ ∈ [257/200, 261/200]`, `Hstar ∈ [7904983/8000000, 15904983/16000000]`, 59 panels, max sharpened score ≤ 0.409692667 < 0.4097). -/
def prawitzN20S15C3 : PrawitzHCellSpec :=
  { hLo := ⟨7904983, 8000000⟩
    hHi := ⟨15904983, 16000000⟩
    zetaLo := ⟨7904983, 8000000⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨507457, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨386695, 549755813888⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1122927, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨781339, 549755813888⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2241309, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1871409, 549755813888⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 15, cell 4 (`ρ ∈ [257/200, 261/200]`, `Hstar ∈ [15904983/16000000, 1/1]`, 67 panels, max sharpened score ≤ 0.409682159 < 0.4097). -/
def prawitzN20S15C4 : PrawitzHCellSpec :=
  { hLo := ⟨15904983, 16000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨15904983, 16000000⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, (.const ⟨129613, 274877906944⟩)) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨315669, 549755813888⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1122927, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨781339, 549755813888⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2241309, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1871409, 549755813888⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨67789, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67789, 204800⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨256753, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨256753, 409600⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 15 certificate on `[257/200, 261/200]`. -/
def prawitzN20Strip15 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨257, 200⟩
    rhoHi := ⟨261, 200⟩
    betaHiLo := ⟨904983, 1000000⟩
    cells := [prawitzN20S15C0, prawitzN20S15C1, prawitzN20S15C2, prawitzN20S15C3, prawitzN20S15C4] }

/-- Strip 16, cell 0 (`ρ ∈ [261/200, 53/40]`, `Hstar ∈ [899199/1000000, 1899199/2000000]`, 42 panels, max sharpened score ≤ 0.409574215 < 0.4097). -/
def prawitzN20S16C0 : PrawitzHCellSpec :=
  { hLo := ⟨899199, 1000000⟩
    hHi := ⟨1899199, 2000000⟩
    zetaLo := ⟨899199, 1000000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨3, 549755813888⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨407, 1099511627776⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨50373, 137438953472⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨327083, 549755813888⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1004381, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1470359, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨3925477, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨6876999, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4120539, 274877906944⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨30189, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 16, cell 1 (`ρ ∈ [261/200, 53/40]`, `Hstar ∈ [1899199/2000000, 3899199/4000000]`, 44 panels, max sharpened score ≤ 0.409678873 < 0.4097). -/
def prawitzN20S16C1 : PrawitzHCellSpec :=
  { hLo := ⟨1899199, 2000000⟩
    hHi := ⟨3899199, 4000000⟩
    zetaLo := ⟨1899199, 2000000⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨373, 1099511627776⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨186265, 549755813888⟩)) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨605777, 1099511627776⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨931837, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1366953, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1879, 1073741824⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2611091, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨3200403, 549755813888⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨7349707, 549755813888⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨32269347, 1099511627776⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11619, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11619, 40960⟩, tR := ⟨31471, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31471, 102400⟩, tR := ⟨18159, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18159, 51200⟩, tR := ⟨8233, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8233, 20480⟩, tR := ⟨11503, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11503, 25600⟩, tR := ⟨50859, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50859, 102400⟩, tR := ⟨27853, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27853, 51200⟩, tR := ⟨60553, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60553, 102400⟩, tR := ⟨125953, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125953, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 16, cell 2 (`ρ ∈ [261/200, 53/40]`, `Hstar ∈ [3899199/4000000, 1/1]`, 68 panels, max sharpened score ≤ 0.409696226 < 0.4097). -/
def prawitzN20S16C2 : PrawitzHCellSpec :=
  { hLo := ⟨3899199, 4000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨3899199, 4000000⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1366953, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1879, 1073741824⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2611091, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1871409, 549755813888⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨6051045, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨16891, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16891, 51200⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7019, 8192⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7269, 8192⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 16 certificate on `[261/200, 53/40]`. -/
def prawitzN20Strip16 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨261, 200⟩
    rhoHi := ⟨53, 40⟩
    betaHiLo := ⟨899199, 1000000⟩
    cells := [prawitzN20S16C0, prawitzN20S16C1, prawitzN20S16C2] }

/-- Strip 17, cell 0 (`ρ ∈ [53/40, 269/200]`, `Hstar ∈ [223367/250000, 473367/500000]`, 40 panels, max sharpened score ≤ 0.409427397 < 0.4097). -/
def prawitzN20S17C0 : PrawitzHCellSpec :=
  { hLo := ⟨223367, 250000⟩
    hHi := ⟨473367, 500000⟩
    zetaLo := ⟨223367, 250000⟩
    c := ⟨69, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, (.const ⟨37, 1099511627776⟩)) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨115, 274877906944⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨48149, 68719476736⟩)) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1192299, 1099511627776⟩)) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨880425, 549755813888⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2327891, 549755813888⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨8294767, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨4120539, 274877906944⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨36162189, 1099511627776⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨15007, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 17, cell 1 (`ρ ∈ [53/40, 269/200]`, `Hstar ∈ [473367/500000, 1/1]`, 74 panels, max sharpened score ≤ 0.409692487 < 0.4097). -/
def prawitzN20S17C1 : PrawitzHCellSpec :=
  { hLo := ⟨473367, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨473367, 500000⟩
    c := ⟨67, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2701, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2701, 35840⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨15119, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15119, 179200⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨16733, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16733, 179200⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2621, 25600⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨19961, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨19961, 179200⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨863, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨1517151, 1099511627776⟩)) },
      { tL := ⟨863, 7168⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1791789, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2965611, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨3948257, 1099511627776⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2692853, 549755813888⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨8462865, 1099511627776⟩)) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨19261, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨19261, 89600⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨55659, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨55659, 204800⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨33857, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33857, 102400⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨38679, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨38679, 102400⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨13889, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13889, 25600⟩, tR := ⟨57967, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨57967, 102400⟩, tR := ⟨30189, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 17 certificate on `[53/40, 269/200]`. -/
def prawitzN20Strip17 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨53, 40⟩
    rhoHi := ⟨269, 200⟩
    betaHiLo := ⟨223367, 250000⟩
    cells := [prawitzN20S17C0, prawitzN20S17C1] }

/-- Strip 18, cell 0 (`ρ ∈ [269/200, 273/200]`, `Hstar ∈ [221947/250000, 471947/500000]`, 38 panels, max sharpened score ≤ 0.409466919 < 0.4097). -/
def prawitzN20S18C0 : PrawitzHCellSpec :=
  { hLo := ⟨221947, 250000⟩
    hHi := ⟨471947, 500000⟩
    zetaLo := ⟨221947, 250000⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨669, 51200⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
      { tL := ⟨669, 51200⟩, tR := ⟨469, 25600⟩, smooth := some (.line, .exact, (.const ⟨61, 1099511627776⟩)) },
      { tL := ⟨469, 25600⟩, tR := ⟨369, 12800⟩, smooth := some (.line, .exact, (.const ⟨457, 549755813888⟩)) },
      { tL := ⟨369, 12800⟩, tR := ⟨1007, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨319, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨319, 6400⟩, tR := ⟨309, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨309, 5120⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2083, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2083, 25600⟩, tR := ⟨147, 1600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨147, 1600⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, (.const ⟨543871, 549755813888⟩)) },
      { tL := ⟨2621, 25600⟩, tR := ⟨289, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨888067, 549755813888⟩)) },
      { tL := ⟨289, 2560⟩, tR := ⟨3159, 25600⟩, smooth := some ((.coord .right), .exact, (.const ⟨2740143, 1099511627776⟩)) },
      { tL := ⟨3159, 25600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2013919, 549755813888⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨1983, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨10875263, 1099511627776⟩)) },
      { tL := ⟨1983, 12800⟩, tR := ⟨563, 3200⟩, smooth := some ((.coord .right), .exact, (.const ⟨2418417, 137438953472⟩)) },
      { tL := ⟨563, 3200⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨23301535, 549755813888⟩)) },
      { tL := ⟨2521, 12800⟩, tR := ⟨279, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨51065759, 549755813888⟩)) },
      { tL := ⟨279, 1280⟩, tR := ⟨3059, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3059, 12800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5807, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5807, 20480⟩, tR := ⟨15723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15723, 51200⟩, tR := ⟨9067, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9067, 25600⟩, tR := ⟨4109, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4109, 10240⟩, tR := ⟨5739, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5739, 12800⟩, tR := ⟨25367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25367, 51200⟩, tR := ⟨57967, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨57967, 102400⟩, tR := ⟨30189, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30189, 51200⟩, tR := ⟨62789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62789, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨681, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 18, cell 1 (`ρ ∈ [269/200, 273/200]`, `Hstar ∈ [471947/500000, 1/1]`, 56 panels, max sharpened score ≤ 0.409687553 < 0.4097). -/
def prawitzN20S18C1 : PrawitzHCellSpec :=
  { hLo := ⟨471947, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨471947, 500000⟩
    c := ⟨66, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1650961, 1099511627776⟩)) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨2372597, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨1646825, 549755813888⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨69283, 17179869184⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨90741, 17179869184⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨940081, 137438953472⟩)) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5760877, 549755813888⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨4312459, 274877906944⟩)) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨52067365, 1099511627776⟩)) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨6373, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6373, 12800⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨14573, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14573, 25600⟩, tR := ⟨7591, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨15791, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨335, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨335, 512⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 18 certificate on `[269/200, 273/200]`. -/
def prawitzN20Strip18 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨269, 200⟩
    rhoHi := ⟨273, 200⟩
    betaHiLo := ⟨221947, 250000⟩
    cells := [prawitzN20S18C0, prawitzN20S18C1] }

/-- Strip 19, cell 0 (`ρ ∈ [273/200, 277/200]`, `Hstar ∈ [11027/12500, 23527/25000]`, 38 panels, max sharpened score ≤ 0.408197581 < 0.4097). -/
def prawitzN20S19C0 : PrawitzHCellSpec :=
  { hLo := ⟨11027, 12500⟩
    hHi := ⟨23527, 25000⟩
    zetaLo := ⟨11027, 12500⟩
    c := ⟨68, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1807, 128000⟩, smooth := some (.line, .exact, (.const ⟨15, 1099511627776⟩)) },
      { tL := ⟨1807, 128000⟩, tR := ⟨1307, 64000⟩, smooth := some (.line, .exact, (.const ⟨129, 1099511627776⟩)) },
      { tL := ⟨1307, 64000⟩, tR := ⟨3421, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3421, 128000⟩, tR := ⟨1057, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1057, 32000⟩, tR := ⟨2921, 64000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2921, 64000⟩, tR := ⟨233, 4000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨233, 4000⟩, tR := ⟨907, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2671, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 32000⟩, tR := ⟨6149, 64000⟩, smooth := some ((.coord .right), .exact, (.const ⟨118187, 137438953472⟩)) },
      { tL := ⟨6149, 64000⟩, tR := ⟨1739, 16000⟩, smooth := some ((.coord .right), .exact, (.const ⟨1793181, 1099511627776⟩)) },
      { tL := ⟨1739, 16000⟩, tR := ⟨7763, 64000⟩, smooth := some ((.coord .right), .exact, (.const ⟨3117681, 1099511627776⟩)) },
      { tL := ⟨7763, 64000⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨2525047, 549755813888⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨9377, 64000⟩, smooth := some ((.coord .right), .exact, (.const ⟨1927681, 274877906944⟩)) },
      { tL := ⟨9377, 64000⟩, tR := ⟨1273, 8000⟩, smooth := some ((.coord .right), .exact, (.const ⟨5596913, 549755813888⟩)) },
      { tL := ⟨1273, 8000⟩, tR := ⟨5899, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨31259969, 1099511627776⟩)) },
      { tL := ⟨5899, 32000⟩, tR := ⟨3353, 16000⟩, smooth := some ((.coord .right), .exact, (.const ⟨75798217, 1099511627776⟩)) },
      { tL := ⟨3353, 16000⟩, tR := ⟨7513, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨45486275, 274877906944⟩)) },
      { tL := ⟨7513, 32000⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨28821, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28821, 51200⟩, tR := ⟨15007, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 19, cell 1 (`ρ ∈ [273/200, 277/200]`, `Hstar ∈ [23527/25000, 1/1]`, 48 panels, max sharpened score ≤ 0.409463256 < 0.4097). -/
def prawitzN20S19C1 : PrawitzHCellSpec :=
  { hLo := ⟨23527, 25000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨23527, 25000⟩
    c := ⟨66, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨3, 549755813888⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨2774323, 1099511627776⟩)) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨484747, 137438953472⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1314979, 274877906944⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨3472541, 549755813888⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨4475193, 549755813888⟩)) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5760877, 549755813888⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨25558263, 1099511627776⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨52067365, 1099511627776⟩)) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨60203, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 19 certificate on `[273/200, 277/200]`. -/
def prawitzN20Strip19 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨273, 200⟩
    rhoHi := ⟨277, 200⟩
    betaHiLo := ⟨11027, 12500⟩
    cells := [prawitzN20S19C0, prawitzN20S19C1] }

/-- Strip 20, cell 0 (`ρ ∈ [277/200, 281/200]`, `Hstar ∈ [876583/1000000, 1/1]`, 64 panels, max sharpened score ≤ 0.409659988 < 0.4097). -/
def prawitzN20S20C0 : PrawitzHCellSpec :=
  { hLo := ⟨876583, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨876583, 1000000⟩
    c := ⟨13, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨3, 549755813888⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨1087, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1087, 35840⟩, tR := ⟨3121, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨1007, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨491, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨8663, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8663, 179200⟩, tR := ⟨947, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨10277, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10277, 179200⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨11891, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11891, 179200⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨4170951, 1099511627776⟩)) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨5702319, 1099511627776⟩)) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨118649, 17179869184⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨14419, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨4937955, 549755813888⟩)) },
      { tL := ⟨14419, 89600⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨6286147, 549755813888⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨16033, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨15694957, 1099511627776⟩)) },
      { tL := ⟨16033, 89600⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨5613747, 274877906944⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨32319901, 1099511627776⟩)) },
      { tL := ⟨2521, 12800⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨44231225, 549755813888⟩)) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨13921, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13921, 51200⟩, tR := ⟨1453, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1453, 5120⟩, tR := ⟨3937, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3937, 12800⟩, tR := ⟨8483, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8483, 25600⟩, tR := ⟨2273, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2273, 6400⟩, tR := ⟨9701, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9701, 25600⟩, tR := ⟨1031, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1031, 2560⟩, tR := ⟨1441, 3200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1441, 3200⟩, tR := ⟨6373, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6373, 12800⟩, tR := ⟨3491, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3491, 6400⟩, tR := ⟨14573, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14573, 25600⟩, tR := ⟨7591, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7591, 12800⟩, tR := ⟨15791, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15791, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 20 certificate on `[277/200, 281/200]`. -/
def prawitzN20Strip20 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨277, 200⟩
    rhoHi := ⟨281, 200⟩
    betaHiLo := ⟨876583, 1000000⟩
    cells := [prawitzN20S20C0] }

/-- Strip 21, cell 0 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [862863/1000000, 1862863/2000000]`, 44 panels, max sharpened score ≤ 0.409303184 < 0.4097). -/
def prawitzN20S21C0 : PrawitzHCellSpec :=
  { hLo := ⟨862863, 1000000⟩
    hHi := ⟨1862863, 2000000⟩
    zetaLo := ⟨862863, 1000000⟩
    c := ⟨66, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨619, 1099511627776⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨3639777, 274877906944⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨25227461, 1099511627776⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨20300969, 549755813888⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨30733615, 549755813888⟩)) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨99550877, 1099511627776⟩)) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨2817919, 17179869184⟩)) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨115609, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨115609, 204800⟩, tR := ⟨60203, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨1359, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1359, 2048⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 21, cell 1 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [1862863/2000000, 3862863/4000000]`, 49 panels, max sharpened score ≤ 0.409668025 < 0.4097). -/
def prawitzN20S21C1 : PrawitzHCellSpec :=
  { hLo := ⟨1862863, 2000000⟩
    hHi := ⟨3862863, 4000000⟩
    zetaLo := ⟨1862863, 2000000⟩
    c := ⟨13, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨7, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨3821, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3821, 179200⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨2561, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2561, 17920⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨10851297, 1099511627776⟩)) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨5822977, 274877906944⟩)) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨37571969, 1099511627776⟩)) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨14254179, 274877906944⟩)) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨44231225, 549755813888⟩)) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨40093767, 274877906944⟩)) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11609, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 40960⟩, tR := ⟨31421, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31421, 102400⟩, tR := ⟨67639, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨67639, 204800⟩, tR := ⟨18109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18109, 51200⟩, tR := ⟨8203, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8203, 20480⟩, tR := ⟨11453, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11453, 25600⟩, tR := ⟨50609, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50609, 102400⟩, tR := ⟨27703, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27703, 51200⟩, tR := ⟨115609, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨115609, 204800⟩, tR := ⟨60203, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨60203, 102400⟩, tR := ⟨125203, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨125203, 204800⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨3453, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3453, 4096⟩, tR := ⟨895, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨895, 1024⟩, tR := ⟨3707, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3707, 4096⟩, tR := ⟨1917, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1917, 2048⟩, tR := ⟨3961, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3961, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 21, cell 2 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [3862863/4000000, 7862863/8000000]`, 60 panels, max sharpened score ≤ 0.409525677 < 0.4097). -/
def prawitzN20S21C2 : PrawitzHCellSpec :=
  { hLo := ⟨3862863, 4000000⟩
    hHi := ⟨7862863, 8000000⟩
    zetaLo := ⟨3862863, 4000000⟩
    c := ⟨64, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨9239, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9239, 179200⟩, tR := ⟨1011, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨927, 7168⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨24917, 179200⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨26659, 179200⟩, tR := ⟨55931, 358400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨55931, 358400⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨3381225, 274877906944⟩)) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨9519433, 549755813888⟩)) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12242871, 549755813888⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨7725585, 274877906944⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨38334843, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨37932501, 549755813888⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨138727797, 1099511627776⟩)) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨251146517, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨1549, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1549, 5120⟩, tR := ⟨4161, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4161, 12800⟩, tR := ⟨8899, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8899, 25600⟩, tR := ⟨2369, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2369, 6400⟩, tR := ⟨1063, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1063, 2560⟩, tR := ⟨1473, 3200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1473, 3200⟩, tR := ⟨6469, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6469, 12800⟩, tR := ⟨3523, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3523, 6400⟩, tR := ⟨14669, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14669, 25600⟩, tR := ⟨7623, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7623, 12800⟩, tR := ⟨15823, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15823, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨335, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨335, 512⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 21, cell 3 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [7862863/8000000, 15862863/16000000]`, 64 panels, max sharpened score ≤ 0.409684794 < 0.4097). -/
def prawitzN20S21C3 : PrawitzHCellSpec :=
  { hLo := ⟨7862863, 8000000⟩
    hHi := ⟨15862863, 16000000⟩
    zetaLo := ⟨7862863, 8000000⟩
    c := ⟨64, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨9239, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9239, 179200⟩, tR := ⟨1011, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨10981, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10981, 179200⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨927, 7168⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨24917, 179200⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨26659, 179200⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨906169, 68719476736⟩)) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨9519433, 549755813888⟩)) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12242871, 549755813888⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨7725585, 274877906944⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨38334843, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨50673607, 1099511627776⟩)) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17916489, 274877906944⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨138727797, 1099511627776⟩)) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨251146517, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨12387, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12387, 40960⟩, tR := ⟨33263, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33263, 102400⟩, tR := ⟨71117, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨71117, 204800⟩, tR := ⟨18927, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18927, 51200⟩, tR := ⟨8489, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8489, 20480⟩, tR := ⟨11759, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11759, 25600⟩, tR := ⟨51627, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨51627, 102400⟩, tR := ⟨28109, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28109, 51200⟩, tR := ⟨117027, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨117027, 204800⟩, tR := ⟨60809, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨60809, 102400⟩, tR := ⟨126209, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨126209, 204800⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 21, cell 4 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [15862863/16000000, 31862863/32000000]`, 67 panels, max sharpened score ≤ 0.409696451 < 0.4097). -/
def prawitzN20S21C4 : PrawitzHCellSpec :=
  { hLo := ⟨15862863, 16000000⟩
    hHi := ⟨31862863, 32000000⟩
    zetaLo := ⟨15862863, 16000000⟩
    c := ⟨64, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨9239, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9239, 179200⟩, tR := ⟨1011, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨10981, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10981, 179200⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨12723, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12723, 179200⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨2893, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2893, 35840⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨927, 7168⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨24917, 179200⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨26659, 179200⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨906169, 68719476736⟩)) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨9519433, 549755813888⟩)) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12242871, 549755813888⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨7725585, 274877906944⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨38334843, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨50673607, 1099511627776⟩)) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17916489, 274877906944⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨20733, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨20733, 89600⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨251146517, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨6191, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6191, 20480⟩, tR := ⟨16619, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16619, 51200⟩, tR := ⟨35521, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35521, 102400⟩, tR := ⟨9451, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9451, 25600⟩, tR := ⟨4237, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4237, 10240⟩, tR := ⟨5867, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5867, 12800⟩, tR := ⟨25751, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25751, 51200⟩, tR := ⟨14017, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14017, 25600⟩, tR := ⟨58351, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨58351, 102400⟩, tR := ⟨30317, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30317, 51200⟩, tR := ⟨62917, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62917, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 21, cell 5 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [31862863/32000000, 63862863/64000000]`, 70 panels, max sharpened score ≤ 0.409695932 < 0.4097). -/
def prawitzN20S21C5 : PrawitzHCellSpec :=
  { hLo := ⟨31862863, 32000000⟩
    hHi := ⟨63862863, 64000000⟩
    zetaLo := ⟨31862863, 32000000⟩
    c := ⟨64, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨9239, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9239, 179200⟩, tR := ⟨1011, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨10981, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10981, 179200⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨12723, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12723, 179200⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨2893, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2893, 35840⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨16207, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16207, 179200⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨17949, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨17949, 179200⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨927, 7168⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨24917, 179200⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨26659, 179200⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨906169, 68719476736⟩)) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨9519433, 549755813888⟩)) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12242871, 549755813888⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨7725585, 274877906944⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨38334843, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨50673607, 1099511627776⟩)) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17916489, 274877906944⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨20733, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨20733, 89600⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨251146517, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨6191, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6191, 20480⟩, tR := ⟨16619, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16619, 51200⟩, tR := ⟨35521, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35521, 102400⟩, tR := ⟨9451, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9451, 25600⟩, tR := ⟨40087, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40087, 102400⟩, tR := ⟨4237, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4237, 10240⟩, tR := ⟨5867, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5867, 12800⟩, tR := ⟨25751, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25751, 51200⟩, tR := ⟨14017, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14017, 25600⟩, tR := ⟨58351, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨58351, 102400⟩, tR := ⟨30317, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30317, 51200⟩, tR := ⟨62917, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62917, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Strip 21, cell 6 (`ρ ∈ [281/200, 291/200]`, `Hstar ∈ [63862863/64000000, 1/1]`, 74 panels, max sharpened score ≤ 0.409695499 < 0.4097). -/
def prawitzN20S21C6 : PrawitzHCellSpec :=
  { hLo := ⟨63862863, 64000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨63862863, 64000000⟩
    c := ⟨64, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨3671, 358400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3671, 358400⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨9239, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9239, 179200⟩, tR := ⟨1011, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨10981, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10981, 179200⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨12723, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12723, 179200⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨2893, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2893, 35840⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨16207, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16207, 179200⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨17949, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨17949, 179200⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨2813, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2813, 25600⟩, tR := ⟨21433, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨21433, 179200⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨927, 7168⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨24917, 179200⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨26659, 179200⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨28401, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨28401, 179200⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨9519433, 549755813888⟩)) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨12242871, 549755813888⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨7725585, 274877906944⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨38334843, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨50673607, 1099511627776⟩)) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨17916489, 274877906944⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨20733, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨20733, 89600⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5401, 22400⟩, tR := ⟨899, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨899, 3584⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨6191, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6191, 20480⟩, tR := ⟨16619, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16619, 51200⟩, tR := ⟨35521, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35521, 102400⟩, tR := ⟨9451, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9451, 25600⟩, tR := ⟨40087, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40087, 102400⟩, tR := ⟨4237, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4237, 10240⟩, tR := ⟨5867, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5867, 12800⟩, tR := ⟨25751, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25751, 51200⟩, tR := ⟨14017, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14017, 25600⟩, tR := ⟨58351, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨58351, 102400⟩, tR := ⟨30317, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨30317, 51200⟩, tR := ⟨62917, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨62917, 102400⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 21 certificate on `[281/200, 291/200]`. -/
def prawitzN20Strip21 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨281, 200⟩
    rhoHi := ⟨291, 200⟩
    betaHiLo := ⟨862863, 1000000⟩
    cells := [prawitzN20S21C0, prawitzN20S21C1, prawitzN20S21C2, prawitzN20S21C3, prawitzN20S21C4, prawitzN20S21C5, prawitzN20S21C6] }

/-- Strip 22, cell 0 (`ρ ∈ [291/200, 301/200]`, `Hstar ∈ [849453/1000000, 1849453/2000000]`, 39 panels, max sharpened score ≤ 0.409050189 < 0.4097). -/
def prawitzN20S22C0 : PrawitzHCellSpec :=
  { hLo := ⟨849453, 1000000⟩
    hHi := ⟨1849453, 2000000⟩
    zetaLo := ⟨849453, 1000000⟩
    c := ⟨13, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1807, 128000⟩, smooth := some (.line, .exact, (.const ⟨5, 274877906944⟩)) },
      { tL := ⟨1807, 128000⟩, tR := ⟨1307, 64000⟩, smooth := some (.line, .exact, (.const ⟨171, 1099511627776⟩)) },
      { tL := ⟨1307, 64000⟩, tR := ⟨3421, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3421, 128000⟩, tR := ⟨1057, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1057, 32000⟩, tR := ⟨2921, 64000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2921, 64000⟩, tR := ⟨233, 4000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨233, 4000⟩, tR := ⟨907, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2671, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 32000⟩, tR := ⟨6149, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6149, 64000⟩, tR := ⟨1739, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 16000⟩, tR := ⟨7763, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7763, 64000⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨9377, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9377, 64000⟩, tR := ⟨1273, 8000⟩, smooth := some ((.coord .right), .exact, (.const ⟨10043751, 549755813888⟩)) },
      { tL := ⟨1273, 8000⟩, tR := ⟨5899, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨53163441, 1099511627776⟩)) },
      { tL := ⟨5899, 32000⟩, tR := ⟨3353, 16000⟩, smooth := some ((.coord .right), .exact, (.const ⟨99490025, 1099511627776⟩)) },
      { tL := ⟨3353, 16000⟩, tR := ⟨7513, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨42364583, 274877906944⟩)) },
      { tL := ⟨7513, 32000⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, (.const ⟨280687329, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨28821, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28821, 51200⟩, tR := ⟨15007, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 22, cell 1 (`ρ ∈ [291/200, 301/200]`, `Hstar ∈ [1849453/2000000, 3849453/4000000]`, 41 panels, max sharpened score ≤ 0.409622165 < 0.4097). -/
def prawitzN20S22C1 : PrawitzHCellSpec :=
  { hLo := ⟨1849453, 2000000⟩
    hHi := ⟨3849453, 4000000⟩
    zetaLo := ⟨1849453, 2000000⟩
    c := ⟨64, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨669, 51200⟩, smooth := some (.line, .exact, (.const ⟨3, 274877906944⟩)) },
      { tL := ⟨669, 51200⟩, tR := ⟨469, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨469, 25600⟩, tR := ⟨369, 12800⟩, smooth := some (.line, .exact, (.const ⟨1229, 1099511627776⟩)) },
      { tL := ⟨369, 12800⟩, tR := ⟨1007, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨319, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨319, 6400⟩, tR := ⟨309, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨309, 5120⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2083, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2083, 25600⟩, tR := ⟨147, 1600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨147, 1600⟩, tR := ⟨2621, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2621, 25600⟩, tR := ⟨289, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨289, 2560⟩, tR := ⟨3159, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3159, 25600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨3697, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3697, 25600⟩, tR := ⟨1983, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1983, 12800⟩, tR := ⟨563, 3200⟩, smooth := some ((.coord .right), .exact, (.const ⟨36025009, 1099511627776⟩)) },
      { tL := ⟨563, 3200⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨62789895, 1099511627776⟩)) },
      { tL := ⟨2521, 12800⟩, tR := ⟨279, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨50835997, 549755813888⟩)) },
      { tL := ⟨279, 1280⟩, tR := ⟨3059, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨154980661, 1099511627776⟩)) },
      { tL := ⟨3059, 12800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, (.const ⟨247662075, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨2901, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2901, 10240⟩, tR := ⟨7849, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7849, 25600⟩, tR := ⟨4521, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4521, 12800⟩, tR := ⟨2047, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2047, 5120⟩, tR := ⟨2857, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2857, 6400⟩, tR := ⟨12621, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12621, 25600⟩, tR := ⟨6907, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6907, 12800⟩, tR := ⟨28821, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28821, 51200⟩, tR := ⟨15007, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15007, 25600⟩, tR := ⟨31207, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31207, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 22, cell 2 (`ρ ∈ [291/200, 301/200]`, `Hstar ∈ [3849453/4000000, 1/1]`, 57 panels, max sharpened score ≤ 0.409677621 < 0.4097). -/
def prawitzN20S22C2 : PrawitzHCellSpec :=
  { hLo := ⟨3849453, 4000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨3849453, 4000000⟩
    c := ⟨63, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨523, 11200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨1011, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨12023, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12023, 89600⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨921, 6400⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨31549863, 1099511627776⟩)) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1261113, 34359738368⟩)) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨50775931, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨98114911, 1099511627776⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨71912107, 549755813888⟩)) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨222604909, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, (.const ⟨384893893, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨3093, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3093, 10240⟩, tR := ⟨8297, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8297, 25600⟩, tR := ⟨17723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17723, 51200⟩, tR := ⟨4713, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4713, 12800⟩, tR := ⟨2111, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2111, 5120⟩, tR := ⟨2921, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2921, 6400⟩, tR := ⟨12813, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12813, 25600⟩, tR := ⟨6971, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 12800⟩, tR := ⟨29013, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨29013, 51200⟩, tR := ⟨15071, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15071, 25600⟩, tR := ⟨31271, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31271, 51200⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 22 certificate on `[291/200, 301/200]`. -/
def prawitzN20Strip22 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨291, 200⟩
    rhoHi := ⟨301, 200⟩
    betaHiLo := ⟨849453, 1000000⟩
    cells := [prawitzN20S22C0, prawitzN20S22C1, prawitzN20S22C2] }

/-- Strip 23, cell 0 (`ρ ∈ [301/200, 311/200]`, `Hstar ∈ [209087/250000, 459087/500000]`, 36 panels, max sharpened score ≤ 0.408277008 < 0.4097). -/
def prawitzN20S23C0 : PrawitzHCellSpec :=
  { hLo := ⟨209087, 250000⟩
    hHi := ⟨459087, 500000⟩
    zetaLo := ⟨209087, 250000⟩
    c := ⟨64, 25⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1307, 64000⟩, smooth := some (.line, .exact, (.const ⟨3, 17179869184⟩)) },
      { tL := ⟨1307, 64000⟩, tR := ⟨1057, 32000⟩, smooth := some (.line, .exact, (.const ⟨841, 274877906944⟩)) },
      { tL := ⟨1057, 32000⟩, tR := ⟨2921, 64000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2921, 64000⟩, tR := ⟨233, 4000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨233, 4000⟩, tR := ⟨907, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2671, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 32000⟩, tR := ⟨6149, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6149, 64000⟩, tR := ⟨1739, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 16000⟩, tR := ⟨7763, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7763, 64000⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨9377, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9377, 64000⟩, tR := ⟨1273, 8000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1273, 8000⟩, tR := ⟨5899, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨62571199, 1099511627776⟩)) },
      { tL := ⟨5899, 32000⟩, tR := ⟨3353, 16000⟩, smooth := some ((.coord .right), .exact, (.const ⟨119353237, 1099511627776⟩)) },
      { tL := ⟨3353, 16000⟩, tR := ⟨7513, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨25952769, 137438953472⟩)) },
      { tL := ⟨7513, 32000⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, (.const ⟨83927871, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11599, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11599, 40960⟩, tR := ⟨31371, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨31371, 102400⟩, tR := ⟨18059, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18059, 51200⟩, tR := ⟨8173, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8173, 20480⟩, tR := ⟨11403, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11403, 25600⟩, tR := ⟨50359, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50359, 102400⟩, tR := ⟨27553, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27553, 51200⟩, tR := ⟨114959, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨114959, 204800⟩, tR := ⟨59853, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨59853, 102400⟩, tR := ⟨124453, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨124453, 204800⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨1353, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1353, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Strip 23, cell 1 (`ρ ∈ [301/200, 311/200]`, `Hstar ∈ [459087/500000, 1/1]`, 49 panels, max sharpened score ≤ 0.409639347 < 0.4097). -/
def prawitzN20S23C1 : PrawitzHCellSpec :=
  { hLo := ⟨459087, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨459087, 500000⟩
    c := ⟨61, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨3313, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨523, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨1011, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨12023, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12023, 89600⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨921, 6400⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8189, 44800⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, (.const ⟨70347041, 1099511627776⟩)) },
      { tL := ⟨453, 2240⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨110462555, 1099511627776⟩)) },
      { tL := ⟨9931, 44800⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨165212275, 1099511627776⟩)) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨118575333, 549755813888⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, (.const ⟨82173677, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨12397, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12397, 40960⟩, tR := ⟨33313, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33313, 102400⟩, tR := ⟨71267, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨71267, 204800⟩, tR := ⟨18977, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18977, 51200⟩, tR := ⟨8519, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8519, 20480⟩, tR := ⟨11809, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11809, 25600⟩, tR := ⟨51877, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨51877, 102400⟩, tR := ⟨28259, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28259, 51200⟩, tR := ⟨117677, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨117677, 204800⟩, tR := ⟨61159, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨61159, 102400⟩, tR := ⟨126959, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨126959, 204800⟩, tR := ⟨329, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨329, 512⟩, tR := ⟨713, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨713, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 23 certificate on `[301/200, 311/200]`. -/
def prawitzN20Strip23 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨301, 200⟩
    rhoHi := ⟨311, 200⟩
    betaHiLo := ⟨209087, 250000⟩
    cells := [prawitzN20S23C0, prawitzN20S23C1] }

/-- Strip 24, cell 0 (`ρ ∈ [311/200, 321/200]`, `Hstar ∈ [41177/50000, 1/1]`, 52 panels, max sharpened score ≤ 0.409657417 < 0.4097). -/
def prawitzN20S24C0 : PrawitzHCellSpec :=
  { hLo := ⟨41177, 50000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨41177, 50000⟩
    c := ⟨12, 5⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨2271, 179200⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨4013, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4013, 179200⟩, tR := ⟨1221, 44800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1221, 44800⟩, tR := ⟨1151, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1151, 35840⟩, tR := ⟨3313, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3313, 89600⟩, tR := ⟨523, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨523, 11200⟩, tR := ⟨1011, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1011, 17920⟩, tR := ⟨2963, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2963, 44800⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨1917, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1917, 22400⟩, tR := ⟨8539, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8539, 89600⟩, tR := ⟨941, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨941, 8960⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10281, 89600⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨697, 5600⟩, tR := ⟨12023, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨12023, 89600⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨921, 6400⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3659, 22400⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9931, 44800⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, (.const ⟨196434269, 1099511627776⟩)) },
      { tL := ⟨5401, 22400⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, (.const ⟨286035603, 1099511627776⟩)) },
      { tL := ⟨11673, 44800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, (.const ⟨25154189, 68719476736⟩)) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨1549, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1549, 5120⟩, tR := ⟨4161, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4161, 12800⟩, tR := ⟨8899, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8899, 25600⟩, tR := ⟨2369, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2369, 6400⟩, tR := ⟨1063, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1063, 2560⟩, tR := ⟨1473, 3200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1473, 3200⟩, tR := ⟨6469, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6469, 12800⟩, tR := ⟨2703, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2703, 5120⟩, tR := ⟨3523, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3523, 6400⟩, tR := ⟨14669, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨14669, 25600⟩, tR := ⟨7623, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7623, 12800⟩, tR := ⟨15823, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15823, 25600⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 24 certificate on `[311/200, 321/200]`. -/
def prawitzN20Strip24 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨311, 200⟩
    rhoHi := ⟨321, 200⟩
    betaHiLo := ⟨41177, 50000⟩
    cells := [prawitzN20S24C0] }

/-- Strip 25, cell 0 (`ρ ∈ [321/200, 331/200]`, `Hstar ∈ [405511/500000, 1/1]`, 46 panels, max sharpened score ≤ 0.409520646 < 0.4097). -/
def prawitzN20S25C0 : PrawitzHCellSpec :=
  { hLo := ⟨405511, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨405511, 500000⟩
    c := ⟨12, 5⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1871, 128000⟩, smooth := some (.line, .exact, (.const ⟨25, 1099511627776⟩)) },
      { tL := ⟨1871, 128000⟩, tR := ⟨1371, 64000⟩, smooth := some (.line, .exact, (.const ⟨239, 1099511627776⟩)) },
      { tL := ⟨1371, 64000⟩, tR := ⟨3613, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3613, 128000⟩, tR := ⟨1121, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 32000⟩, tR := ⟨1071, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨3113, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3113, 64000⟩, tR := ⟨7097, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7097, 128000⟩, tR := ⟨249, 4000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨249, 4000⟩, tR := ⟨971, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨2863, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2863, 32000⟩, tR := ⟨6597, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6597, 64000⟩, tR := ⟨1867, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1867, 16000⟩, tR := ⟨8339, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8339, 64000⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨921, 6400⟩, tR := ⟨10081, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10081, 64000⟩, tR := ⟨1369, 8000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1369, 8000⟩, tR := ⟨11823, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11823, 64000⟩, tR := ⟨6347, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6347, 32000⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2713, 12800⟩, tR := ⟨3609, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3609, 16000⟩, tR := ⟨15307, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15307, 64000⟩, tR := ⟨8089, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨284049201, 1099511627776⟩)) },
      { tL := ⟨8089, 32000⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, (.const ⟨290151003, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨12357, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12357, 40960⟩, tR := ⟨33113, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33113, 102400⟩, tR := ⟨70667, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨70667, 204800⟩, tR := ⟨18777, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18777, 51200⟩, tR := ⟨8399, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8399, 20480⟩, tR := ⟨11609, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11609, 25600⟩, tR := ⟨50877, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50877, 102400⟩, tR := ⟨27659, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨27659, 51200⟩, tR := ⟨115077, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨115077, 204800⟩, tR := ⟨59759, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨59759, 102400⟩, tR := ⟨123959, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨123959, 204800⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3193, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3193, 4096⟩, tR := ⟨1657, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1657, 2048⟩, tR := ⟨3435, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3435, 4096⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨3677, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3677, 4096⟩, tR := ⟨1899, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1899, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 25 certificate on `[321/200, 331/200]`. -/
def prawitzN20Strip25 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨321, 200⟩
    rhoHi := ⟨331, 200⟩
    betaHiLo := ⟨405511, 500000⟩
    cells := [prawitzN20S25C0] }

/-- Strip 26, cell 0 (`ρ ∈ [331/200, 341/200]`, `Hstar ∈ [798789/1000000, 1/1]`, 44 panels, max sharpened score ≤ 0.409496450 < 0.4097). -/
def prawitzN20S26C0 : PrawitzHCellSpec :=
  { hLo := ⟨798789, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨798789, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1871, 128000⟩, smooth := some (.line, .exact, (.const ⟨29, 1099511627776⟩)) },
      { tL := ⟨1871, 128000⟩, tR := ⟨1371, 64000⟩, smooth := some (.line, .exact, (.const ⟨277, 1099511627776⟩)) },
      { tL := ⟨1371, 64000⟩, tR := ⟨3613, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3613, 128000⟩, tR := ⟨1121, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 32000⟩, tR := ⟨1071, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨3113, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3113, 64000⟩, tR := ⟨249, 4000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨249, 4000⟩, tR := ⟨971, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨2863, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2863, 32000⟩, tR := ⟨6597, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6597, 64000⟩, tR := ⟨1867, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1867, 16000⟩, tR := ⟨8339, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8339, 64000⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨921, 6400⟩, tR := ⟨10081, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10081, 64000⟩, tR := ⟨1369, 8000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1369, 8000⟩, tR := ⟨11823, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11823, 64000⟩, tR := ⟨6347, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6347, 32000⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2713, 12800⟩, tR := ⟨3609, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3609, 16000⟩, tR := ⟨8089, 32000⟩, smooth := some ((.coord .right), .exact, (.const ⟨425459361, 1099511627776⟩)) },
      { tL := ⟨8089, 32000⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, (.const ⟨715090237, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨12327, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12327, 40960⟩, tR := ⟨32963, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32963, 102400⟩, tR := ⟨18627, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18627, 51200⟩, tR := ⟨8309, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8309, 20480⟩, tR := ⟨11459, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11459, 25600⟩, tR := ⟨50127, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨50127, 102400⟩, tR := ⟨27209, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨27209, 51200⟩, tR := ⟨113127, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨113127, 204800⟩, tR := ⟨58709, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨58709, 102400⟩, tR := ⟨121709, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨121709, 204800⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨2589, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2589, 4096⟩, tR := ⟨699, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨699, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1467, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨199, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨199, 256⟩, tR := ⟨103, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨103, 128⟩, tR := ⟨213, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨213, 256⟩, tR := ⟨55, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨55, 64⟩, tR := ⟨227, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨227, 256⟩, tR := ⟨117, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨117, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 26 certificate on `[331/200, 341/200]`. -/
def prawitzN20Strip26 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨331, 200⟩
    rhoHi := ⟨341, 200⟩
    betaHiLo := ⟨798789, 1000000⟩
    cells := [prawitzN20S26C0] }

/-- Strip 27, cell 0 (`ρ ∈ [341/200, 351/200]`, `Hstar ∈ [786833/1000000, 1/1]`, 42 panels, max sharpened score ≤ 0.409685555 < 0.4097). -/
def prawitzN20S27C0 : PrawitzHCellSpec :=
  { hLo := ⟨786833, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨786833, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1807, 128000⟩, smooth := some (.line, .exact, (.const ⟨27, 1099511627776⟩)) },
      { tL := ⟨1807, 128000⟩, tR := ⟨1307, 64000⟩, smooth := some (.line, .exact, (.const ⟨239, 1099511627776⟩)) },
      { tL := ⟨1307, 64000⟩, tR := ⟨3421, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3421, 128000⟩, tR := ⟨1057, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1057, 32000⟩, tR := ⟨1007, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨2921, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2921, 64000⟩, tR := ⟨233, 4000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨233, 4000⟩, tR := ⟨907, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2671, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 32000⟩, tR := ⟨6149, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6149, 64000⟩, tR := ⟨1739, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 16000⟩, tR := ⟨7763, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7763, 64000⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨9377, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9377, 64000⟩, tR := ⟨1273, 8000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1273, 8000⟩, tR := ⟨10991, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10991, 64000⟩, tR := ⟨5899, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5899, 32000⟩, tR := ⟨3353, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3353, 16000⟩, tR := ⟨7513, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7513, 32000⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, (.const ⟨288433291, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5767, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5767, 20480⟩, tR := ⟨15523, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15523, 51200⟩, tR := ⟨33257, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33257, 102400⟩, tR := ⟨8867, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8867, 25600⟩, tR := ⟨3989, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3989, 10240⟩, tR := ⟨5539, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5539, 12800⟩, tR := ⟨24367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨24367, 51200⟩, tR := ⟨13289, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨13289, 25600⟩, tR := ⟨55367, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨55367, 102400⟩, tR := ⟨28789, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨28789, 51200⟩, tR := ⟨59789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨59789, 102400⟩, tR := ⟨155, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨155, 256⟩, tR := ⟨347, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨347, 512⟩, tR := ⟨731, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨731, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1639, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1639, 2048⟩, tR := ⟨3381, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3381, 4096⟩, tR := ⟨871, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨871, 1024⟩, tR := ⟨3587, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3587, 4096⟩, tR := ⟨1845, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1845, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 27 certificate on `[341/200, 351/200]`. -/
def prawitzN20Strip27 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨341, 200⟩
    rhoHi := ⟨351, 200⟩
    betaHiLo := ⟨786833, 1000000⟩
    cells := [prawitzN20S27C0] }

/-- Strip 28, cell 0 (`ρ ∈ [351/200, 361/200]`, `Hstar ∈ [775149/1000000, 1/1]`, 44 panels, max sharpened score ≤ 0.409529376 < 0.4097). -/
def prawitzN20S28C0 : PrawitzHCellSpec :=
  { hLo := ⟨775149, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨775149, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨7, 549755813888⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨277, 274877906944⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨719, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨719, 2560⟩, tR := ⟨1931, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1931, 6400⟩, tR := ⟨4129, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4129, 12800⟩, tR := ⟨1099, 3200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1099, 3200⟩, tR := ⟨493, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨493, 1280⟩, tR := ⟨683, 1600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨683, 1600⟩, tR := ⟨2999, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2999, 6400⟩, tR := ⟨1633, 3200⟩, smooth := some (.line, .exact) },
      { tL := ⟨1633, 3200⟩, tR := ⟨3533, 6400⟩, smooth := some (.line, .exact) },
      { tL := ⟨3533, 6400⟩, tR := ⟨7333, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨7333, 12800⟩, tR := ⟨19, 32⟩, smooth := some (.line, .exact) },
      { tL := ⟨19, 32⟩, tR := ⟨157, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨157, 256⟩, tR := ⟨43, 64⟩, smooth := some (.curve, .exact) },
      { tL := ⟨43, 64⟩, tR := ⟨91, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨91, 128⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1583, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1583, 2048⟩, tR := ⟨815, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨815, 1024⟩, tR := ⟨1677, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1677, 2048⟩, tR := ⟨431, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨431, 512⟩, tR := ⟨1771, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1771, 2048⟩, tR := ⟨909, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨909, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 28 certificate on `[351/200, 361/200]`. -/
def prawitzN20Strip28 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨351, 200⟩
    rhoHi := ⟨361, 200⟩
    betaHiLo := ⟨775149, 1000000⟩
    cells := [prawitzN20S28C0] }

/-- Strip 29, cell 0 (`ρ ∈ [361/200, 371/200]`, `Hstar ∈ [763729/1000000, 1/1]`, 47 panels, max sharpened score ≤ 0.409604524 < 0.4097). -/
def prawitzN20S29C0 : PrawitzHCellSpec :=
  { hLo := ⟨763729, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨763729, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1807, 128000⟩, smooth := some (.line, .exact, (.const ⟨17, 549755813888⟩)) },
      { tL := ⟨1807, 128000⟩, tR := ⟨1307, 64000⟩, smooth := some (.line, .exact, (.const ⟨153, 549755813888⟩)) },
      { tL := ⟨1307, 64000⟩, tR := ⟨3421, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3421, 128000⟩, tR := ⟨1057, 32000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1057, 32000⟩, tR := ⟨1007, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1007, 25600⟩, tR := ⟨2921, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2921, 64000⟩, tR := ⟨6649, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6649, 128000⟩, tR := ⟨233, 4000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨233, 4000⟩, tR := ⟨907, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨2671, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 32000⟩, tR := ⟨6149, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6149, 64000⟩, tR := ⟨1739, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 16000⟩, tR := ⟨7763, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7763, 64000⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨9377, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9377, 64000⟩, tR := ⟨1273, 8000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1273, 8000⟩, tR := ⟨10991, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10991, 64000⟩, tR := ⟨5899, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5899, 32000⟩, tR := ⟨2521, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2521, 12800⟩, tR := ⟨3353, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3353, 16000⟩, tR := ⟨7513, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7513, 32000⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨11479, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11479, 40960⟩, tR := ⟨30771, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨30771, 102400⟩, tR := ⟨65689, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨65689, 204800⟩, tR := ⟨17459, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17459, 51200⟩, tR := ⟨7813, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7813, 20480⟩, tR := ⟨10803, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10803, 25600⟩, tR := ⟨47359, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨47359, 102400⟩, tR := ⟨25753, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨25753, 51200⟩, tR := ⟨107159, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨107159, 204800⟩, tR := ⟨55653, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨55653, 102400⟩, tR := ⟨115453, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨115453, 204800⟩, tR := ⟨299, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨299, 512⟩, tR := ⟨1281, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1281, 2048⟩, tR := ⟨683, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨683, 1024⟩, tR := ⟨1451, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1451, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3157, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3157, 4096⟩, tR := ⟨1621, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1621, 2048⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨853, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨853, 1024⟩, tR := ⟨3497, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3497, 4096⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨469, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨469, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 29 certificate on `[361/200, 371/200]`. -/
def prawitzN20Strip29 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨361, 200⟩
    rhoHi := ⟨371, 200⟩
    betaHiLo := ⟨763729, 1000000⟩
    cells := [prawitzN20S29C0] }

/-- Strip 30, cell 0 (`ρ ∈ [371/200, 19/10]`, `Hstar ∈ [94209/125000, 1/1]`, 48 panels, max sharpened score ≤ 0.409686555 < 0.4097). -/
def prawitzN20S30C0 : PrawitzHCellSpec :=
  { hLo := ⟨94209, 125000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨94209, 125000⟩
    c := ⟨12, 5⟩
    tau := ⟨13, 50⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨2207, 179200⟩, smooth := some (.line, .exact, (.const ⟨17, 1099511627776⟩)) },
      { tL := ⟨2207, 179200⟩, tR := ⟨1507, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1507, 89600⟩, tR := ⟨1157, 44800⟩, smooth := some (.line, .exact, (.const ⟨693, 549755813888⟩)) },
      { tL := ⟨1157, 44800⟩, tR := ⟨3121, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3121, 89600⟩, tR := ⟨491, 11200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨491, 11200⟩, tR := ⟨947, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨947, 17920⟩, tR := ⟨2771, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2771, 44800⟩, tR := ⟨907, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨907, 12800⟩, tR := ⟨1789, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 22400⟩, tR := ⟨7963, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7963, 89600⟩, tR := ⟨877, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨877, 8960⟩, tR := ⟨9577, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9577, 89600⟩, tR := ⟨649, 5600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨649, 5600⟩, tR := ⟨11191, 89600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11191, 89600⟩, tR := ⟨857, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨857, 6400⟩, tR := ⟨3403, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3403, 22400⟩, tR := ⟨7613, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7613, 44800⟩, tR := ⟨421, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨421, 2240⟩, tR := ⟨9227, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9227, 44800⟩, tR := ⟨5017, 22400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5017, 22400⟩, tR := ⟨10841, 44800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10841, 44800⟩, tR := ⟨13, 50⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨13, 50⟩, tR := ⟨5727, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5727, 20480⟩, tR := ⟨15323, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15323, 51200⟩, tR := ⟨32657, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32657, 102400⟩, tR := ⟨8667, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8667, 25600⟩, tR := ⟨3869, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3869, 10240⟩, tR := ⟨5339, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5339, 12800⟩, tR := ⟨23367, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨23367, 51200⟩, tR := ⟨12689, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨12689, 25600⟩, tR := ⟨52767, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨52767, 102400⟩, tR := ⟨27389, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨27389, 51200⟩, tR := ⟨56789, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨56789, 102400⟩, tR := ⟨147, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨147, 256⟩, tR := ⟨1221, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1221, 2048⟩, tR := ⟨633, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨633, 1024⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨723, 1024⟩, tR := ⟨1491, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1491, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1575, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1575, 2048⟩, tR := ⟨807, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨807, 1024⟩, tR := ⟨1653, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1653, 2048⟩, tR := ⟨423, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨423, 512⟩, tR := ⟨885, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨885, 1024⟩, tR := ⟨231, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨231, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 30 certificate on `[371/200, 19/10]`. -/
def prawitzN20Strip30 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨371, 200⟩
    rhoHi := ⟨19, 10⟩
    betaHiLo := ⟨94209, 125000⟩
    cells := [prawitzN20S30C0] }

/-- Full 31-strip / 105-cell cover certificate for `ns = [20]` on `ρ ∈ [6/5, 19/10]`. -/
def prawitzN20Cover : PrawitzCoverSpec :=
  { ns := [20]
    rhoStart := ⟨6, 5⟩
    rhoEnd := ⟨19, 10⟩
    eps := prawitzDefaultEps
    target := prawitzFourierTarget
    strips := [prawitzN20Strip00, prawitzN20Strip01, prawitzN20Strip02, prawitzN20Strip03, prawitzN20Strip04, prawitzN20Strip05, prawitzN20Strip06, prawitzN20Strip07, prawitzN20Strip08, prawitzN20Strip09, prawitzN20Strip10, prawitzN20Strip11, prawitzN20Strip12, prawitzN20Strip13, prawitzN20Strip14, prawitzN20Strip15, prawitzN20Strip16, prawitzN20Strip17, prawitzN20Strip18, prawitzN20Strip19, prawitzN20Strip20, prawitzN20Strip21, prawitzN20Strip22, prawitzN20Strip23, prawitzN20Strip24, prawitzN20Strip25, prawitzN20Strip26, prawitzN20Strip27, prawitzN20Strip28, prawitzN20Strip29, prawitzN20Strip30] }

/-- Shared 31-strip / 105-cell cover certificate across `ns = [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]` on `ρ ∈ [6/5, 19/10]`. -/
def prawitzN20To39Cover : PrawitzCoverSpec :=
  { ns := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
    rhoStart := ⟨6, 5⟩
    rhoEnd := ⟨19, 10⟩
    eps := prawitzDefaultEps
    target := prawitzFourierTarget
    strips := prawitzN20Cover.strips }

end BerryEsseen
