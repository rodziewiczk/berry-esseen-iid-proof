module

public import BerryEsseen.Certificates.PrawitzCellData

/-!
# Prawitz Certificate Data for n = 10..14 on [71/50, 15/8]

Generated deterministically from `HIGHRHO10_14_UNCONDITIONAL_PLAN_V1`
(schedule SHA-256 `f84c695b9dbab8ea96d4d1040454805ebd70f8b8b1bbb9288abcd6ccd6acc1c2`).

Contains pure finite certificate data only (`PrawitzHCellSpec`,
`PrawitzRhoStripSpec`, `PrawitzCoverSpec`), importing solely
`BerryEsseen.Certificates.PrawitzCellData`.
-/

@[expose] public section

namespace BerryEsseen

/-- Strip 00, cell 0 (`ρ ∈ [71/50, 57/40]`, `Hstar ∈ [435529/500000, 1/1]`, 140 panels, max sharpened score ≤ 0.409696099 < 0.4097). -/
def prawitzN10To14S00C0 : PrawitzHCellSpec :=
  { hLo := ⟨435529, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨435529, 500000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 2048⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 2048⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨827, 81920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨827, 81920⟩, tR := ⟨507, 40960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨507, 40960⟩, tR := ⟨1201, 81920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1201, 81920⟩, tR := ⟨347, 20480⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨347, 20480⟩, tR := ⟨315, 16384⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨315, 16384⟩, tR := ⟨881, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨881, 40960⟩, tR := ⟨1949, 81920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1949, 81920⟩, tR := ⟨267, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨2323, 81920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2323, 81920⟩, tR := ⟨251, 8192⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨251, 8192⟩, tR := ⟨2697, 81920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2697, 81920⟩, tR := ⟨721, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨721, 20480⟩, tR := ⟨3071, 81920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3071, 81920⟩, tR := ⟨1629, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1629, 40960⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨2003, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2003, 40960⟩, tR := ⟨219, 4096⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨219, 4096⟩, tR := ⟨2377, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2377, 40960⟩, tR := ⟨641, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨641, 10240⟩, tR := ⟨2751, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2751, 40960⟩, tR := ⟨1469, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1469, 20480⟩, tR := ⟨625, 8192⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨625, 8192⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨3499, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3499, 40960⟩, tR := ⟨1843, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1843, 20480⟩, tR := ⟨3873, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3873, 40960⟩, tR := ⟨203, 2048⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨203, 2048⟩, tR := ⟨4247, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4247, 40960⟩, tR := ⟨2217, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2217, 20480⟩, tR := ⟨4621, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4621, 40960⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨999, 8192⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨999, 8192⟩, tR := ⟨2591, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2591, 20480⟩, tR := ⟨5369, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5369, 40960⟩, tR := ⟨1389, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1389, 10240⟩, tR := ⟨5743, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5743, 40960⟩, tR := ⟨593, 4096⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨593, 4096⟩, tR := ⟨6117, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6117, 40960⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2559, 16384⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2559, 16384⟩, tR := ⟨6491, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6491, 40960⟩, tR := ⟨13169, 81920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨13169, 81920⟩, tR := ⟨3339, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3339, 20480⟩, tR := ⟨13543, 81920⟩, smooth := some ((.coord .right), .exact, (.const ⟨10213145, 1099511627776⟩)) },
      { tL := ⟨13543, 81920⟩, tR := ⟨1373, 8192⟩, smooth := some ((.coord .right), .exact, (.const ⟨5419827, 549755813888⟩)) },
      { tL := ⟨1373, 8192⟩, tR := ⟨13917, 81920⟩, smooth := some ((.coord .right), .exact, (.const ⟨5744887, 549755813888⟩)) },
      { tL := ⟨13917, 81920⟩, tR := ⟨1763, 10240⟩, smooth := some ((.coord .right), .exact, (.const ⟨3040883, 274877906944⟩)) },
      { tL := ⟨1763, 10240⟩, tR := ⟨14291, 81920⟩, smooth := some ((.coord .right), .exact, (.const ⟨6430453, 549755813888⟩)) },
      { tL := ⟨14291, 81920⟩, tR := ⟨7239, 40960⟩, smooth := some ((.coord .right), .exact, (.const ⟨13792569, 1099511627776⟩)) },
      { tL := ⟨7239, 40960⟩, tR := ⟨3713, 20480⟩, smooth := some ((.coord .right), .exact, (.const ⟨16873251, 1099511627776⟩)) },
      { tL := ⟨3713, 20480⟩, tR := ⟨7613, 40960⟩, smooth := some ((.coord .right), .exact, (.const ⟨20482687, 1099511627776⟩)) },
      { tL := ⟨7613, 40960⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨24741303, 1099511627776⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨7987, 40960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7987, 40960⟩, tR := ⟨4087, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4087, 20480⟩, tR := ⟨8361, 40960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8361, 40960⟩, tR := ⟨2137, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2137, 10240⟩, tR := ⟨1747, 8192⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1747, 8192⟩, tR := ⟨4461, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4461, 20480⟩, tR := ⟨9109, 40960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9109, 40960⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨967, 4096⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨967, 4096⟩, tR := ⟨2511, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2511, 10240⟩, tR := ⟨5209, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5209, 20480⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨5583, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5583, 20480⟩, tR := ⟨577, 2048⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨577, 2048⟩, tR := ⟨5957, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5957, 20480⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25433, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25433, 81920⟩, tR := ⟨2629, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2629, 8192⟩, tR := ⟨27147, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27147, 81920⟩, tR := ⟨7001, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7001, 20480⟩, tR := ⟨28861, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28861, 81920⟩, tR := ⟨14859, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14859, 40960⟩, tR := ⟨6115, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6115, 16384⟩, tR := ⟨3929, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3929, 10240⟩, tR := ⟨32289, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32289, 81920⟩, tR := ⟨16573, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16573, 40960⟩, tR := ⟨34003, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨34003, 81920⟩, tR := ⟨1743, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1743, 4096⟩, tR := ⟨35717, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35717, 81920⟩, tR := ⟨18287, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18287, 40960⟩, tR := ⟨37431, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨37431, 81920⟩, tR := ⟨7829, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7829, 16384⟩, tR := ⟨20001, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨20001, 40960⟩, tR := ⟨40859, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40859, 81920⟩, tR := ⟨10429, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10429, 20480⟩, tR := ⟨42573, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨42573, 81920⟩, tR := ⟨4343, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4343, 8192⟩, tR := ⟨44287, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨44287, 81920⟩, tR := ⟨5643, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5643, 10240⟩, tR := ⟨46001, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨46001, 81920⟩, tR := ⟨23429, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23429, 40960⟩, tR := ⟨9543, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9543, 16384⟩, tR := ⟨12143, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12143, 20480⟩, tR := ⟨49429, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49429, 81920⟩, tR := ⟨25143, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25143, 40960⟩, tR := ⟨51143, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨51143, 81920⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨2659, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2659, 4096⟩, tR := ⟨1359, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1359, 2048⟩, tR := ⟨2777, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2777, 4096⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨2895, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2895, 4096⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3013, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3013, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3135, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3135, 4096⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1599, 2048⟩, tR := ⟨6459, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6459, 8192⟩, tR := ⟨3261, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3261, 4096⟩, tR := ⟨6585, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6585, 8192⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨831, 1024⟩, tR := ⟨6711, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6711, 8192⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3387, 4096⟩, tR := ⟨6837, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6837, 8192⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1725, 2048⟩, tR := ⟨6963, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6963, 8192⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3513, 4096⟩, tR := ⟨7089, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7089, 8192⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨447, 512⟩, tR := ⟨7215, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7215, 8192⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3639, 4096⟩, tR := ⟨7341, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7341, 8192⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨7467, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7467, 8192⟩, tR := ⟨3765, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3765, 4096⟩, tR := ⟨7593, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7593, 8192⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨7719, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7719, 8192⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨7845, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7845, 8192⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨255, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨255, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 00 certificate on `[71/50, 57/40]`. -/
def prawitzN10To14Strip00 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨71, 50⟩
    rhoHi := ⟨57, 40⟩
    betaHiLo := ⟨435529, 500000⟩
    cells := [prawitzN10To14S00C0] }

/-- Strip 01, cell 0 (`ρ ∈ [57/40, 143/100]`, `Hstar ∈ [217421/250000, 1/1]`, 103 panels, max sharpened score ≤ 0.409691774 < 0.4097). -/
def prawitzN10To14S01C0 : PrawitzHCellSpec :=
  { hLo := ⟨217421, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨217421, 250000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨11219, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11219, 71680⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨11621273, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨13358695, 1099511627776⟩)) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨15256821, 1099511627776⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨8658883, 549755813888⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨19944511, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨12380315, 549755813888⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨30550491, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨6357, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6357, 20480⟩, tR := ⟨657, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨657, 2048⟩, tR := ⟨6783, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6783, 20480⟩, tR := ⟨1749, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 5120⟩, tR := ⟨7209, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7209, 20480⟩, tR := ⟨3711, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3711, 10240⟩, tR := ⟨1527, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1527, 4096⟩, tR := ⟨981, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨981, 2560⟩, tR := ⟨4137, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4137, 10240⟩, tR := ⟨435, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨435, 1024⟩, tR := ⟨4563, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4563, 10240⟩, tR := ⟨597, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨597, 1280⟩, tR := ⟨4989, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4989, 10240⟩, tR := ⟨2601, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2601, 5120⟩, tR := ⟨10617, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10617, 20480⟩, tR := ⟨11043, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11043, 20480⟩, tR := ⟨11469, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11469, 20480⟩, tR := ⟨5841, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5841, 10240⟩, tR := ⟨2379, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2379, 4096⟩, tR := ⟨3027, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3027, 5120⟩, tR := ⟨12321, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12321, 20480⟩, tR := ⟨6267, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6267, 10240⟩, tR := ⟨12747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12747, 20480⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨1311, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1311, 2048⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨693, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨723, 1024⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨753, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨753, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6269, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6269, 8192⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3197, 4096⟩, tR := ⟨6519, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6519, 8192⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 01 certificate on `[57/40, 143/100]`. -/
def prawitzN10To14Strip01 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨57, 40⟩
    rhoHi := ⟨143, 100⟩
    betaHiLo := ⟨217421, 250000⟩
    cells := [prawitzN10To14S01C0] }

/-- Strip 02, cell 0 (`ρ ∈ [143/100, 287/200]`, `Hstar ∈ [434157/500000, 1/1]`, 91 panels, max sharpened score ≤ 0.409696424 < 0.4097). -/
def prawitzN10To14S02C0 : PrawitzHCellSpec :=
  { hLo := ⟨434157, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨434157, 500000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨65, 1099511627776⟩)) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨10437071, 1099511627776⟩)) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨12090689, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨13911587, 1099511627776⟩)) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨15904093, 1099511627776⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨18071191, 1099511627776⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨10207201, 549755813888⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨31167841, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨4214743, 68719476736⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25423, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25423, 81920⟩, tR := ⟨2627, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2627, 8192⟩, tR := ⟨27117, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27117, 81920⟩, tR := ⟨6991, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6991, 20480⟩, tR := ⟨14829, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14829, 40960⟩, tR := ⟨3919, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3919, 10240⟩, tR := ⟨16523, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16523, 40960⟩, tR := ⟨1737, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1737, 4096⟩, tR := ⟨18217, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18217, 40960⟩, tR := ⟨2383, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2383, 5120⟩, tR := ⟨19911, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19911, 40960⟩, tR := ⟨10379, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10379, 20480⟩, tR := ⟨4321, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4321, 8192⟩, tR := ⟨5613, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5613, 10240⟩, tR := ⟨23299, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23299, 40960⟩, tR := ⟨12073, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12073, 20480⟩, tR := ⟨49139, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49139, 81920⟩, tR := ⟨24993, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24993, 40960⟩, tR := ⟨50833, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50833, 81920⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨1353, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1353, 2048⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨2889, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2889, 4096⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3011, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3011, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1567, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1567, 2048⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨799, 1024⟩, tR := ⟨1629, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1629, 2048⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1691, 2048⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 02 certificate on `[143/100, 287/200]`. -/
def prawitzN10To14Strip02 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨143, 100⟩
    rhoHi := ⟨287, 200⟩
    betaHiLo := ⟨434157, 500000⟩
    cells := [prawitzN10To14S02C0] }

/-- Strip 03, cell 0 (`ρ ∈ [287/200, 1441/1000]`, `Hstar ∈ [866673/1000000, 1/1]`, 102 panels, max sharpened score ≤ 0.409695871 < 0.4097). -/
def prawitzN10To14S03C0 : PrawitzHCellSpec :=
  { hLo := ⟨866673, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨866673, 1000000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨11593, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11593, 71680⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨14589855, 1099511627776⟩)) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨2087321, 137438953472⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨18996477, 1099511627776⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨21486211, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨12380315, 549755813888⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨30550491, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25423, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25423, 81920⟩, tR := ⟨2627, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2627, 8192⟩, tR := ⟨27117, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27117, 81920⟩, tR := ⟨6991, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6991, 20480⟩, tR := ⟨28811, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28811, 81920⟩, tR := ⟨14829, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14829, 40960⟩, tR := ⟨6101, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6101, 16384⟩, tR := ⟨3919, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3919, 10240⟩, tR := ⟨16523, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16523, 40960⟩, tR := ⟨1737, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1737, 4096⟩, tR := ⟨18217, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18217, 40960⟩, tR := ⟨2383, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2383, 5120⟩, tR := ⟨19911, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19911, 40960⟩, tR := ⟨10379, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10379, 20480⟩, tR := ⟨85573, 163840⟩, smooth := some (.line, .exact) },
      { tL := ⟨85573, 163840⟩, tR := ⟨44057, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨44057, 81920⟩, tR := ⟨45751, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨45751, 81920⟩, tR := ⟨23299, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23299, 40960⟩, tR := ⟨9489, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9489, 16384⟩, tR := ⟨12073, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12073, 20480⟩, tR := ⟨49139, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49139, 81920⟩, tR := ⟨24993, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24993, 40960⟩, tR := ⟨50833, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50833, 81920⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨1353, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1353, 2048⟩, tR := ⟨2767, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2767, 4096⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨2889, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2889, 4096⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3011, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3011, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6267, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6267, 8192⟩, tR := ⟨3195, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3195, 4096⟩, tR := ⟨6513, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6513, 8192⟩, tR := ⟨1659, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1659, 2048⟩, tR := ⟨6759, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6759, 8192⟩, tR := ⟨3441, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3441, 4096⟩, tR := ⟨7005, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7005, 8192⟩, tR := ⟨891, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨891, 1024⟩, tR := ⟨7251, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7251, 8192⟩, tR := ⟨3687, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3687, 4096⟩, tR := ⟨7497, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7497, 8192⟩, tR := ⟨1905, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1905, 2048⟩, tR := ⟨7743, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7743, 8192⟩, tR := ⟨3933, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3933, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 03 certificate on `[287/200, 1441/1000]`. -/
def prawitzN10To14Strip03 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨287, 200⟩
    rhoHi := ⟨1441, 1000⟩
    betaHiLo := ⟨866673, 1000000⟩
    cells := [prawitzN10To14S03C0] }

/-- Strip 04, cell 0 (`ρ ∈ [1441/1000, 1447/1000]`, `Hstar ∈ [865037/1000000, 1/1]`, 90 panels, max sharpened score ≤ 0.409689853 < 0.4097). -/
def prawitzN10To14S04C0 : PrawitzHCellSpec :=
  { hLo := ⟨865037, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨865037, 1000000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨17, 274877906944⟩)) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨6627603, 549755813888⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨7642133, 549755813888⟩)) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨8756203, 549755813888⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨19944863, 1099511627776⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨22585441, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨794887, 34359738368⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨9609305, 274877906944⟩)) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨12709, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12709, 40960⟩, tR := ⟨1313, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 4096⟩, tR := ⟨13551, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13551, 40960⟩, tR := ⟨3493, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3493, 10240⟩, tR := ⟨7407, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7407, 20480⟩, tR := ⟨1957, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1957, 5120⟩, tR := ⟨8249, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8249, 20480⟩, tR := ⟨867, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨867, 2048⟩, tR := ⟨9091, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9091, 20480⟩, tR := ⟨1189, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1189, 2560⟩, tR := ⟨9933, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9933, 20480⟩, tR := ⟨5177, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5177, 10240⟩, tR := ⟨2155, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2155, 4096⟩, tR := ⟨2799, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2799, 5120⟩, tR := ⟨11617, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11617, 20480⟩, tR := ⟨6019, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6019, 10240⟩, tR := ⟨24497, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24497, 40960⟩, tR := ⟨12459, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12459, 20480⟩, tR := ⟨25339, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25339, 40960⟩, tR := ⟨161, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 256⟩, tR := ⟨675, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨675, 1024⟩, tR := ⟨1381, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1381, 2048⟩, tR := ⟨353, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨353, 512⟩, tR := ⟨1443, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1443, 2048⟩, tR := ⟨737, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨737, 1024⟩, tR := ⟨1505, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1505, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3133, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3133, 4096⟩, tR := ⟨1597, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1597, 2048⟩, tR := ⟨3255, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3255, 4096⟩, tR := ⟨829, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨829, 1024⟩, tR := ⟨3377, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3377, 4096⟩, tR := ⟨1719, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1719, 2048⟩, tR := ⟨3499, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3499, 4096⟩, tR := ⟨445, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨445, 512⟩, tR := ⟨3621, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3621, 4096⟩, tR := ⟨1841, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1841, 2048⟩, tR := ⟨3743, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3743, 4096⟩, tR := ⟨951, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨951, 1024⟩, tR := ⟨3865, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3865, 4096⟩, tR := ⟨1963, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1963, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 04 certificate on `[1441/1000, 1447/1000]`. -/
def prawitzN10To14Strip04 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨1441, 1000⟩
    rhoHi := ⟨1447, 1000⟩
    betaHiLo := ⟨865037, 1000000⟩
    cells := [prawitzN10To14S04C0] }

/-- Strip 05, cell 0 (`ρ ∈ [1447/1000, 291/200]`, `Hstar ∈ [862863/1000000, 1/1]`, 127 panels, max sharpened score ≤ 0.409696098 < 0.4097). -/
def prawitzN10To14S05C0 : PrawitzHCellSpec :=
  { hLo := ⟨862863, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨862863, 1000000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨667, 61440⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨667, 61440⟩, tR := ⟨427, 30720⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨427, 30720⟩, tR := ⟨347, 20480⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨347, 20480⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨307, 15360⟩, tR := ⟨283, 12288⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨283, 12288⟩, tR := ⟨267, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨1789, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1789, 61440⟩, tR := ⟨247, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨247, 7680⟩, tR := ⟨721, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨721, 20480⟩, tR := ⟨235, 6144⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨235, 6144⟩, tR := ⟨2537, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2537, 61440⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨2911, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2911, 61440⟩, tR := ⟨1549, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1549, 30720⟩, tR := ⟨219, 4096⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨219, 4096⟩, tR := ⟨217, 3840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨217, 3840⟩, tR := ⟨3659, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3659, 61440⟩, tR := ⟨641, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨641, 10240⟩, tR := ⟨4033, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4033, 61440⟩, tR := ⟨211, 3072⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨211, 3072⟩, tR := ⟨1469, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1469, 20480⟩, tR := ⟨2297, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2297, 30720⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨2671, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 30720⟩, tR := ⟨1429, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1429, 15360⟩, tR := ⟨203, 2048⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨203, 2048⟩, tR := ⟨101, 960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨101, 960⟩, tR := ⟨3419, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3419, 30720⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨3793, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3793, 30720⟩, tR := ⟨199, 1536⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨199, 1536⟩, tR := ⟨1389, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1389, 10240⟩, tR := ⟨2177, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2177, 15360⟩, tR := ⟨4541, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4541, 30720⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨983, 6144⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨983, 6144⟩, tR := ⟨3339, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3339, 20480⟩, tR := ⟨2551, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2551, 15360⟩, tR := ⟨10391, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10391, 61440⟩, tR := ⟨1763, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1763, 10240⟩, tR := ⟨2153, 12288⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2153, 12288⟩, tR := ⟨1369, 7680⟩, smooth := some ((.coord .right), .exact, (.const ⟨8764081, 549755813888⟩)) },
      { tL := ⟨1369, 7680⟩, tR := ⟨3713, 20480⟩, smooth := some ((.coord .right), .exact, (.const ⟨9444153, 549755813888⟩)) },
      { tL := ⟨3713, 20480⟩, tR := ⟨5663, 30720⟩, smooth := some ((.coord .right), .exact, (.const ⟨1269691, 68719476736⟩)) },
      { tL := ⟨5663, 30720⟩, tR := ⟨11513, 61440⟩, smooth := some ((.coord .right), .exact, (.const ⟨21808939, 1099511627776⟩)) },
      { tL := ⟨11513, 61440⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨2921289, 137438953472⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨11887, 61440⟩, smooth := some ((.coord .right), .exact, (.const ⟨12499679, 549755813888⟩)) },
      { tL := ⟨11887, 61440⟩, tR := ⟨4087, 20480⟩, smooth := some ((.coord .right), .exact, (.const ⟨7991839, 274877906944⟩)) },
      { tL := ⟨4087, 20480⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨389, 1920⟩, tR := ⟨2527, 12288⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2527, 12288⟩, tR := ⟨2137, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2137, 10240⟩, tR := ⟨3299, 15360⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3299, 15360⟩, tR := ⟨1357, 6144⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1357, 6144⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨7159, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7159, 30720⟩, tR := ⟨3673, 15360⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3673, 15360⟩, tR := ⟨2511, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2511, 10240⟩, tR := ⟨193, 768⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨193, 768⟩, tR := ⟨7907, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7907, 30720⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨8281, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8281, 30720⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2117, 7680⟩, tR := ⟨4421, 15360⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4421, 15360⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨12719, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12719, 40960⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨13581, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨13581, 40960⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨14443, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14443, 40960⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨3061, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3061, 8192⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨16167, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16167, 40960⟩, tR := ⟨8299, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8299, 20480⟩, tR := ⟨17029, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17029, 40960⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨17891, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17891, 40960⟩, tR := ⟨9161, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9161, 20480⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨10023, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10023, 20480⟩, tR := ⟨20477, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨20477, 40960⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨21339, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨21339, 40960⟩, tR := ⟨2177, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2177, 4096⟩, tR := ⟨22201, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22201, 40960⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨23063, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23063, 40960⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨4785, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4785, 8192⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨24787, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24787, 40960⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨25649, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25649, 40960⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨1391, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1391, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨1449, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1449, 2048⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨1507, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1507, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨12543, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨12543, 16384⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨28401, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨28401, 32768⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1791, 2048⟩, tR := ⟨28911, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨28911, 32768⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨14583, 16384⟩, tR := ⟨29421, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29421, 32768⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨29931, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨29931, 32768⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨30441, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30441, 32768⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨30951, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30951, 32768⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 05 certificate on `[1447/1000, 291/200]`. -/
def prawitzN10To14Strip05 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨1447, 1000⟩
    rhoHi := ⟨291, 200⟩
    betaHiLo := ⟨862863, 1000000⟩
    cells := [prawitzN10To14S05C0] }

/-- Strip 06, cell 0 (`ρ ∈ [291/200, 1463/1000]`, `Hstar ∈ [860697/1000000, 1/1]`, 91 panels, max sharpened score ≤ 0.409694589 < 0.4097). -/
def prawitzN10To14S06C0 : PrawitzHCellSpec :=
  { hLo := ⟨860697, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨860697, 1000000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨18377611, 1099511627776⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨10503719, 549755813888⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨373115, 17179869184⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨26999581, 1099511627776⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨15186421, 549755813888⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨17001149, 549755813888⟩)) },
      { tL := ⟨7199, 35840⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨50418655, 1099511627776⟩)) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨7947, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨7947, 35840⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25433, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25433, 81920⟩, tR := ⟨2629, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2629, 8192⟩, tR := ⟨27147, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27147, 81920⟩, tR := ⟨7001, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7001, 20480⟩, tR := ⟨28861, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28861, 81920⟩, tR := ⟨14859, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14859, 40960⟩, tR := ⟨3929, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3929, 10240⟩, tR := ⟨16573, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16573, 40960⟩, tR := ⟨1743, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1743, 4096⟩, tR := ⟨18287, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18287, 40960⟩, tR := ⟨2393, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2393, 5120⟩, tR := ⟨20001, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨20001, 40960⟩, tR := ⟨10429, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10429, 20480⟩, tR := ⟨4343, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4343, 8192⟩, tR := ⟨5643, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5643, 10240⟩, tR := ⟨23429, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23429, 40960⟩, tR := ⟨12143, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12143, 20480⟩, tR := ⟨49429, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49429, 81920⟩, tR := ⟨25143, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25143, 40960⟩, tR := ⟨51143, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨51143, 81920⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨1359, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1359, 2048⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3013, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3013, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3135, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3135, 4096⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1599, 2048⟩, tR := ⟨3261, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3261, 4096⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨831, 1024⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3387, 4096⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 06 certificate on `[291/200, 1463/1000]`. -/
def prawitzN10To14Strip06 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨291, 200⟩
    rhoHi := ⟨1463, 1000⟩
    betaHiLo := ⟨860697, 1000000⟩
    cells := [prawitzN10To14S06C0] }

/-- Strip 07, cell 0 (`ρ ∈ [1463/1000, 147/100]`, `Hstar ∈ [107351/125000, 1/1]`, 68 panels, max sharpened score ≤ 0.409696353 < 0.4097). -/
def prawitzN10To14S07C0 : PrawitzHCellSpec :=
  { hLo := ⟨107351, 125000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨107351, 125000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨29510041, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨9470741, 274877906944⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨47718779, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨29904747, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨10751099, 137438953472⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨121530549, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨657, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨657, 2048⟩, tR := ⟨1749, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 5120⟩, tR := ⟨3711, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3711, 10240⟩, tR := ⟨981, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨981, 2560⟩, tR := ⟨4137, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4137, 10240⟩, tR := ⟨435, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨435, 1024⟩, tR := ⟨4563, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4563, 10240⟩, tR := ⟨597, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨597, 1280⟩, tR := ⟨4989, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4989, 10240⟩, tR := ⟨2601, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2601, 5120⟩, tR := ⟨1083, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1083, 2048⟩, tR := ⟨1407, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1407, 2560⟩, tR := ⟨5841, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5841, 10240⟩, tR := ⟨3027, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3027, 5120⟩, tR := ⟨6267, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6267, 10240⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6769, 8192⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 07 certificate on `[1463/1000, 147/100]`. -/
def prawitzN10To14Strip07 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨1463, 1000⟩
    rhoHi := ⟨147, 100⟩
    betaHiLo := ⟨107351, 125000⟩
    cells := [prawitzN10To14S07C0] }

/-- Strip 08, cell 0 (`ρ ∈ [147/100, 37/25]`, `Hstar ∈ [21403/25000, 1/1]`, 111 panels, max sharpened score ≤ 0.409693340 < 0.4097). -/
def prawitzN10To14S08C0 : PrawitzHCellSpec :=
  { hLo := ⟨21403, 25000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨21403, 25000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨299, 14336⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨299, 14336⟩, tR := ⟨841, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨267, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨257, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨2543, 14336⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2543, 14336⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨13089, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨13089, 71680⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨13463, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨13463, 71680⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨28086385, 1099511627776⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨17313317, 549755813888⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨19438243, 549755813888⟩)) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨43450433, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨12298337, 274877906944⟩)) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨59401687, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨7947, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨35692185, 549755813888⟩)) },
      { tL := ⟨7947, 35840⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨8321, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8321, 35840⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25423, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25423, 81920⟩, tR := ⟨2627, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2627, 8192⟩, tR := ⟨27117, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27117, 81920⟩, tR := ⟨6991, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6991, 20480⟩, tR := ⟨28811, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28811, 81920⟩, tR := ⟨14829, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14829, 40960⟩, tR := ⟨6101, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6101, 16384⟩, tR := ⟨3919, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3919, 10240⟩, tR := ⟨32199, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32199, 81920⟩, tR := ⟨16523, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16523, 40960⟩, tR := ⟨33893, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33893, 81920⟩, tR := ⟨1737, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1737, 4096⟩, tR := ⟨18217, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18217, 40960⟩, tR := ⟨2383, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2383, 5120⟩, tR := ⟨19911, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19911, 40960⟩, tR := ⟨10379, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10379, 20480⟩, tR := ⟨85573, 163840⟩, smooth := some (.line, .exact) },
      { tL := ⟨85573, 163840⟩, tR := ⟨44057, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨44057, 81920⟩, tR := ⟨5613, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5613, 10240⟩, tR := ⟨45751, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨45751, 81920⟩, tR := ⟨23299, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23299, 40960⟩, tR := ⟨9489, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9489, 16384⟩, tR := ⟨12073, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12073, 20480⟩, tR := ⟨49139, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49139, 81920⟩, tR := ⟨24993, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24993, 40960⟩, tR := ⟨50833, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50833, 81920⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨1353, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1353, 2048⟩, tR := ⟨2767, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2767, 4096⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨2889, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2889, 4096⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3011, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3011, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6267, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6267, 8192⟩, tR := ⟨3195, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3195, 4096⟩, tR := ⟨6513, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6513, 8192⟩, tR := ⟨1659, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1659, 2048⟩, tR := ⟨6759, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6759, 8192⟩, tR := ⟨3441, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3441, 4096⟩, tR := ⟨7005, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7005, 8192⟩, tR := ⟨891, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨891, 1024⟩, tR := ⟨7251, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7251, 8192⟩, tR := ⟨3687, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3687, 4096⟩, tR := ⟨7497, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7497, 8192⟩, tR := ⟨1905, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1905, 2048⟩, tR := ⟨7743, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7743, 8192⟩, tR := ⟨3933, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3933, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 08 certificate on `[147/100, 37/25]`. -/
def prawitzN10To14Strip08 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨147, 100⟩
    rhoHi := ⟨37, 25⟩
    betaHiLo := ⟨21403, 25000⟩
    cells := [prawitzN10To14S08C0] }

/-- Strip 09, cell 0 (`ρ ∈ [37/25, 149/100]`, `Hstar ∈ [213361/250000, 1/1]`, 92 panels, max sharpened score ≤ 0.409693211 < 0.4097). -/
def prawitzN10To14S09C0 : PrawitzHCellSpec :=
  { hLo := ⟨213361, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨213361, 250000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨29047991, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨16489853, 549755813888⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨9314761, 274877906944⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨41896105, 1099511627776⟩)) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1465607, 34359738368⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨52275853, 1099511627776⟩)) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨59401687, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨10751099, 137438953472⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨121530549, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨84489331, 549755813888⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25413, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25413, 81920⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨27087, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27087, 81920⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨16473, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16473, 40960⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨18147, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18147, 40960⟩, tR := ⟨2373, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2373, 5120⟩, tR := ⟨19821, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19821, 40960⟩, tR := ⟨10329, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨48849, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨48849, 81920⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨50523, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50523, 81920⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨1347, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1347, 2048⟩, tR := ⟨2757, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2757, 4096⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨2883, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2883, 4096⟩, tR := ⟨1473, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1473, 2048⟩, tR := ⟨3009, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3009, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6265, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6265, 8192⟩, tR := ⟨3193, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3193, 4096⟩, tR := ⟨6507, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6507, 8192⟩, tR := ⟨1657, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1657, 2048⟩, tR := ⟨6749, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6749, 8192⟩, tR := ⟨3435, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3435, 4096⟩, tR := ⟨6991, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6991, 8192⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨7233, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7233, 8192⟩, tR := ⟨3677, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3677, 4096⟩, tR := ⟨7475, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7475, 8192⟩, tR := ⟨1899, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1899, 2048⟩, tR := ⟨7717, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7717, 8192⟩, tR := ⟨3919, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3919, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 09 certificate on `[37/25, 149/100]`. -/
def prawitzN10To14Strip09 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨37, 25⟩
    rhoHi := ⟨149, 100⟩
    betaHiLo := ⟨213361, 250000⟩
    cells := [prawitzN10To14S09C0] }

/-- Strip 10, cell 0 (`ρ ∈ [149/100, 3/2]`, `Hstar ∈ [850781/1000000, 1/1]`, 82 panels, max sharpened score ≤ 0.409686566 < 0.4097). -/
def prawitzN10To14S10C0 : PrawitzHCellSpec :=
  { hLo := ⟨850781, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨850781, 1000000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨17673127, 549755813888⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨39987885, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨22514325, 549755813888⟩)) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨12620031, 274877906944⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨73602265, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨90505735, 1099511627776⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨121530549, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨84489331, 549755813888⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨397, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨397, 1280⟩, tR := ⟨41, 128⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨41, 128⟩, tR := ⟨109, 320⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨109, 320⟩, tR := ⟨231, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨231, 640⟩, tR := ⟨61, 160⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨61, 160⟩, tR := ⟨257, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨257, 640⟩, tR := ⟨27, 64⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27, 64⟩, tR := ⟨283, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨283, 640⟩, tR := ⟨37, 80⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨37, 80⟩, tR := ⟨309, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨309, 640⟩, tR := ⟨161, 320⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨161, 320⟩, tR := ⟨67, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨67, 128⟩, tR := ⟨87, 160⟩, smooth := some (.line, .exact) },
      { tL := ⟨87, 160⟩, tR := ⟨361, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨361, 640⟩, tR := ⟨187, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨187, 320⟩, tR := ⟨387, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨387, 640⟩, tR := ⟨787, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨787, 1280⟩, tR := ⟨5, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨5, 8⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .exact) },
      { tL := ⟨21, 32⟩, tR := ⟨11, 16⟩, smooth := some (.curve, .exact) },
      { tL := ⟨11, 16⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .exact) },
      { tL := ⟨23, 32⟩, tR := ⟨47, 64⟩, smooth := some (.curve, .exact) },
      { tL := ⟨47, 64⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3191, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3191, 4096⟩, tR := ⟨6501, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6501, 8192⟩, tR := ⟨1655, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1655, 2048⟩, tR := ⟨6739, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6739, 8192⟩, tR := ⟨3429, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3429, 4096⟩, tR := ⟨6977, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6977, 8192⟩, tR := ⟨887, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨887, 1024⟩, tR := ⟨7215, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7215, 8192⟩, tR := ⟨3667, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3667, 4096⟩, tR := ⟨7453, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7453, 8192⟩, tR := ⟨1893, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1893, 2048⟩, tR := ⟨7691, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7691, 8192⟩, tR := ⟨3905, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3905, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 10 certificate on `[149/100, 3/2]`. -/
def prawitzN10To14Strip10 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨149, 100⟩
    rhoHi := ⟨3, 2⟩
    betaHiLo := ⟨850781, 1000000⟩
    cells := [prawitzN10To14S10C0] }

/-- Strip 11, cell 0 (`ρ ∈ [3/2, 151/100]`, `Hstar ∈ [848129/1000000, 1/1]`, 63 panels, max sharpened score ≤ 0.409679795 < 0.4097). -/
def prawitzN10To14S11C0 : PrawitzHCellSpec :=
  { hLo := ⟨848129, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨848129, 1000000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨17622997, 549755813888⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨45746961, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨58297535, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨36533515, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨45101545, 549755813888⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨54913865, 549755813888⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨149757695, 1099511627776⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨205255797, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨657, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨657, 2048⟩, tR := ⟨1749, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 5120⟩, tR := ⟨3711, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3711, 10240⟩, tR := ⟨981, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨981, 2560⟩, tR := ⟨4137, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4137, 10240⟩, tR := ⟨435, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨435, 1024⟩, tR := ⟨4563, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4563, 10240⟩, tR := ⟨597, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨597, 1280⟩, tR := ⟨4989, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4989, 10240⟩, tR := ⟨2601, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2601, 5120⟩, tR := ⟨1083, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1083, 2048⟩, tR := ⟨1407, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1407, 2560⟩, tR := ⟨5841, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5841, 10240⟩, tR := ⟨3027, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3027, 5120⟩, tR := ⟨6267, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6267, 10240⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 11 certificate on `[3/2, 151/100]`. -/
def prawitzN10To14Strip11 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨3, 2⟩
    rhoHi := ⟨151, 100⟩
    betaHiLo := ⟨848129, 1000000⟩
    cells := [prawitzN10To14S11C0] }

/-- Strip 12, cell 0 (`ρ ∈ [151/100, 38/25]`, `Hstar ∈ [84549/100000, 1/1]`, 61 panels, max sharpened score ≤ 0.409684123 < 0.4097). -/
def prawitzN10To14S12C0 : PrawitzHCellSpec :=
  { hLo := ⟨84549, 100000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨84549, 100000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨37387375, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨48624067, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨62095365, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨39000375, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨12065011, 137438953472⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨7363093, 68719476736⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨149757695, 1099511627776⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨205255797, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨138748675, 549755813888⟩)) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨649538857, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1313, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 4096⟩, tR := ⟨3493, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3493, 10240⟩, tR := ⟨7407, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7407, 20480⟩, tR := ⟨1957, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1957, 5120⟩, tR := ⟨8249, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8249, 20480⟩, tR := ⟨867, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨867, 2048⟩, tR := ⟨9091, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9091, 20480⟩, tR := ⟨1189, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1189, 2560⟩, tR := ⟨9933, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9933, 20480⟩, tR := ⟨5177, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5177, 10240⟩, tR := ⟨2155, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2155, 4096⟩, tR := ⟨2799, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2799, 5120⟩, tR := ⟨11617, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11617, 20480⟩, tR := ⟨6019, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6019, 10240⟩, tR := ⟨12459, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12459, 20480⟩, tR := ⟨161, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 256⟩, tR := ⟨1319, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1319, 2048⟩, tR := ⟨675, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨675, 1024⟩, tR := ⟨353, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨353, 512⟩, tR := ⟨737, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨737, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3195, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3195, 4096⟩, tR := ⟨1659, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1659, 2048⟩, tR := ⟨3441, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3441, 4096⟩, tR := ⟨891, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨891, 1024⟩, tR := ⟨3687, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3687, 4096⟩, tR := ⟨1905, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1905, 2048⟩, tR := ⟨3933, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3933, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 12 certificate on `[151/100, 38/25]`. -/
def prawitzN10To14Strip12 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨151, 100⟩
    rhoHi := ⟨38, 25⟩
    betaHiLo := ⟨84549, 100000⟩
    cells := [prawitzN10To14S12C0] }

/-- Strip 13, cell 0 (`ρ ∈ [38/25, 153/100]`, `Hstar ∈ [842863/1000000, 1/1]`, 59 panels, max sharpened score ≤ 0.409687056 < 0.4097). -/
def prawitzN10To14S13C0 : PrawitzHCellSpec :=
  { hLo := ⟨842863, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨842863, 1000000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨19795951, 549755813888⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨12897227, 274877906944⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨33006515, 549755813888⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨41547821, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨12881357, 137438953472⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨126071201, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨152324197, 1099511627776⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨282704433, 1099511627776⟩)) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨649538857, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨16473, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16473, 40960⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨18147, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18147, 40960⟩, tR := ⟨2373, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2373, 5120⟩, tR := ⟨19821, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19821, 40960⟩, tR := ⟨10329, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨1347, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1347, 2048⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨1473, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1473, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3193, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3193, 4096⟩, tR := ⟨1657, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1657, 2048⟩, tR := ⟨3435, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3435, 4096⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨3677, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3677, 4096⟩, tR := ⟨1899, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1899, 2048⟩, tR := ⟨3919, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3919, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 13 certificate on `[38/25, 153/100]`. -/
def prawitzN10To14Strip13 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨38, 25⟩
    rhoHi := ⟨153, 100⟩
    betaHiLo := ⟨842863, 1000000⟩
    cells := [prawitzN10To14S13C0] }

/-- Strip 14, cell 0 (`ρ ∈ [153/100, 309/200]`, `Hstar ∈ [167789/200000, 1/1]`, 132 panels, max sharpened score ≤ 0.409695292 < 0.4097). -/
def prawitzN10To14S14C0 : PrawitzHCellSpec :=
  { hLo := ⟨167789, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨167789, 200000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨299, 14336⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨299, 14336⟩, tR := ⟨841, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨267, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨257, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨2243, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2243, 71680⟩, tR := ⟨243, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨2617, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2617, 71680⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨2991, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2991, 71680⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7573, 35840⟩, tR := ⟨15333, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15333, 71680⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨15707, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15707, 71680⟩, tR := ⟨7947, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7947, 35840⟩, tR := ⟨16081, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16081, 71680⟩, tR := ⟨3291, 14336⟩, smooth := some ((.coord .right), .exact, (.const ⟨103659869, 1099511627776⟩)) },
      { tL := ⟨3291, 14336⟩, tR := ⟨16829, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨57289903, 549755813888⟩)) },
      { tL := ⟨16829, 71680⟩, tR := ⟨17203, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨63124665, 549755813888⟩)) },
      { tL := ⟨17203, 71680⟩, tR := ⟨2511, 10240⟩, smooth := some ((.coord .right), .exact, (.const ⟨138685819, 1099511627776⟩)) },
      { tL := ⟨2511, 10240⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨9069, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨174259561, 1099511627776⟩)) },
      { tL := ⟨9069, 35840⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨101804941, 549755813888⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1349, 5120⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨9817, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9817, 35840⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25403, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25403, 81920⟩, tR := ⟨2623, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2623, 8192⟩, tR := ⟨27057, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27057, 81920⟩, tR := ⟨6971, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 20480⟩, tR := ⟨28711, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28711, 81920⟩, tR := ⟨14769, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14769, 40960⟩, tR := ⟨6073, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6073, 16384⟩, tR := ⟨3899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3899, 10240⟩, tR := ⟨32019, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32019, 81920⟩, tR := ⟨16423, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16423, 40960⟩, tR := ⟨33673, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33673, 81920⟩, tR := ⟨1725, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1725, 4096⟩, tR := ⟨35327, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35327, 81920⟩, tR := ⟨18077, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18077, 40960⟩, tR := ⟨36981, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨36981, 81920⟩, tR := ⟨7727, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7727, 16384⟩, tR := ⟨19731, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19731, 40960⟩, tR := ⟨40289, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40289, 81920⟩, tR := ⟨10279, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10279, 20480⟩, tR := ⟨41943, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨41943, 81920⟩, tR := ⟨4277, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4277, 8192⟩, tR := ⟨43597, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨43597, 81920⟩, tR := ⟨5553, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5553, 10240⟩, tR := ⟨45251, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨45251, 81920⟩, tR := ⟨23039, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23039, 40960⟩, tR := ⟨9381, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9381, 16384⟩, tR := ⟨11933, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11933, 20480⟩, tR := ⟨48559, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨48559, 81920⟩, tR := ⟨24693, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24693, 40960⟩, tR := ⟨50213, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50213, 81920⟩, tR := ⟨319, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨319, 512⟩, tR := ⟨5169, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨5169, 8192⟩, tR := ⟨2617, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2617, 4096⟩, tR := ⟨1341, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1341, 2048⟩, tR := ⟨2747, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2747, 4096⟩, tR := ⟨703, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨703, 1024⟩, tR := ⟨2877, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2877, 4096⟩, tR := ⟨1471, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1471, 2048⟩, tR := ⟨3007, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3007, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3131, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3131, 4096⟩, tR := ⟨1595, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1595, 2048⟩, tR := ⟨3249, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3249, 4096⟩, tR := ⟨827, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨827, 1024⟩, tR := ⟨3367, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3367, 4096⟩, tR := ⟨6793, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6793, 8192⟩, tR := ⟨1713, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1713, 2048⟩, tR := ⟨6911, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6911, 8192⟩, tR := ⟨3485, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3485, 4096⟩, tR := ⟨7029, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7029, 8192⟩, tR := ⟨443, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨443, 512⟩, tR := ⟨7147, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7147, 8192⟩, tR := ⟨3603, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3603, 4096⟩, tR := ⟨7265, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7265, 8192⟩, tR := ⟨1831, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1831, 2048⟩, tR := ⟨7383, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7383, 8192⟩, tR := ⟨3721, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3721, 4096⟩, tR := ⟨7501, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7501, 8192⟩, tR := ⟨945, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨945, 1024⟩, tR := ⟨7619, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7619, 8192⟩, tR := ⟨3839, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3839, 4096⟩, tR := ⟨7737, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7737, 8192⟩, tR := ⟨1949, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1949, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 14 certificate on `[153/100, 309/200]`. -/
def prawitzN10To14Strip14 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨153, 100⟩
    rhoHi := ⟨309, 200⟩
    betaHiLo := ⟨167789, 200000⟩
    cells := [prawitzN10To14S14C0] }

/-- Strip 15, cell 0 (`ρ ∈ [309/200, 311/200]`, `Hstar ∈ [209087/250000, 1/1]`, 52 panels, max sharpened score ≤ 0.409695201 < 0.4097). -/
def prawitzN10To14S15C0 : PrawitzHCellSpec :=
  { hLo := ⟨209087, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨209087, 250000⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨597, 549755813888⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨70419933, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨44579807, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨111240369, 1099511627776⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨136944895, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨254312019, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨362107091, 1099511627776⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨575512311, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2627, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2627, 8192⟩, tR := ⟨6991, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6991, 20480⟩, tR := ⟨14829, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14829, 40960⟩, tR := ⟨3919, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3919, 10240⟩, tR := ⟨1737, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1737, 4096⟩, tR := ⟨2383, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2383, 5120⟩, tR := ⟨10379, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10379, 20480⟩, tR := ⟨4321, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4321, 8192⟩, tR := ⟨5613, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5613, 10240⟩, tR := ⟨23299, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23299, 40960⟩, tR := ⟨12073, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12073, 20480⟩, tR := ⟨24993, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24993, 40960⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 15 certificate on `[309/200, 311/200]`. -/
def prawitzN10To14Strip15 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨309, 200⟩
    rhoHi := ⟨311, 200⟩
    betaHiLo := ⟨209087, 250000⟩
    cells := [prawitzN10To14S15C0] }

/-- Strip 16, cell 0 (`ρ ∈ [311/200, 313/200]`, `Hstar ∈ [833763/1000000, 1/1]`, 51 panels, max sharpened score ≤ 0.409693565 < 0.4097). -/
def prawitzN10To14S16C0 : PrawitzHCellSpec :=
  { hLo := ⟨833763, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨833763, 1000000⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨3, 274877906944⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨619, 549755813888⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨74390029, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨47171283, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨180884049, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨67291911, 274877906944⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨384506409, 1099511627776⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨575512311, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1313, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 4096⟩, tR := ⟨3493, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3493, 10240⟩, tR := ⟨7407, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7407, 20480⟩, tR := ⟨1957, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1957, 5120⟩, tR := ⟨8249, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8249, 20480⟩, tR := ⟨867, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨867, 2048⟩, tR := ⟨1189, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1189, 2560⟩, tR := ⟨5177, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5177, 10240⟩, tR := ⟨2155, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2155, 4096⟩, tR := ⟨2799, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2799, 5120⟩, tR := ⟨11617, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11617, 20480⟩, tR := ⟨6019, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6019, 10240⟩, tR := ⟨12459, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12459, 20480⟩, tR := ⟨161, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 256⟩, tR := ⟨675, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨675, 1024⟩, tR := ⟨353, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨353, 512⟩, tR := ⟨737, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨737, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1597, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1597, 2048⟩, tR := ⟨829, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨829, 1024⟩, tR := ⟨1719, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1719, 2048⟩, tR := ⟨445, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨445, 512⟩, tR := ⟨1841, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1841, 2048⟩, tR := ⟨1963, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1963, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 16 certificate on `[311/200, 313/200]`. -/
def prawitzN10To14Strip16 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨311, 200⟩
    rhoHi := ⟨313, 200⟩
    betaHiLo := ⟨833763, 1000000⟩
    cells := [prawitzN10To14S16C0] }

/-- Strip 17, cell 0 (`ρ ∈ [313/200, 63/40]`, `Hstar ∈ [831189/1000000, 1/1]`, 50 panels, max sharpened score ≤ 0.409666210 < 0.4097). -/
def prawitzN10To14S17C0 : PrawitzHCellSpec :=
  { hLo := ⟨831189, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨831189, 1000000⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨427, 30720⟩, smooth := some (.line, .exact, (.const ⟨9, 549755813888⟩)) },
      { tL := ⟨427, 30720⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, (.const ⟨37, 274877906944⟩)) },
      { tL := ⟨307, 15360⟩, tR := ⟨247, 7680⟩, smooth := some (.line, .exact, (.const ⟨2547, 1099511627776⟩)) },
      { tL := ⟨247, 7680⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨217, 3840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨217, 3840⟩, tR := ⟨211, 3072⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨211, 3072⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨1429, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1429, 15360⟩, tR := ⟨101, 960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨101, 960⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨199, 1536⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨199, 1536⟩, tR := ⟨2177, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2177, 15360⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2551, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2551, 15360⟩, tR := ⟨1369, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1369, 7680⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨389, 1920⟩, tR := ⟨3299, 15360⟩, smooth := some ((.coord .right), .exact, (.const ⟨49732573, 549755813888⟩)) },
      { tL := ⟨3299, 15360⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨64806633, 549755813888⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨3673, 15360⟩, smooth := some ((.coord .right), .exact, (.const ⟨165882919, 1099511627776⟩)) },
      { tL := ⟨3673, 15360⟩, tR := ⟨193, 768⟩, smooth := some ((.coord .right), .exact, (.const ⟨208888805, 1099511627776⟩)) },
      { tL := ⟨193, 768⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, (.const ⟨129611827, 549755813888⟩)) },
      { tL := ⟨1349, 5120⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, (.const ⟨2480113, 8589934592⟩)) },
      { tL := ⟨2117, 7680⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨151545321, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨16473, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16473, 40960⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨2373, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2373, 5120⟩, tR := ⟨10329, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨1347, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1347, 2048⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨1473, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1473, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨399, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨399, 512⟩, tR := ⟨207, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨207, 256⟩, tR := ⟨429, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨429, 512⟩, tR := ⟨111, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨111, 128⟩, tR := ⟨459, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨459, 512⟩, tR := ⟨237, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨237, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 17 certificate on `[313/200, 63/40]`. -/
def prawitzN10To14Strip17 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨313, 200⟩
    rhoHi := ⟨63, 40⟩
    betaHiLo := ⟨831189, 1000000⟩
    cells := [prawitzN10To14S17C0] }

/-- Strip 18, cell 0 (`ρ ∈ [63/40, 317/200]`, `Hstar ∈ [207157/250000, 1/1]`, 51 panels, max sharpened score ≤ 0.409582426 < 0.4097). -/
def prawitzN10To14S18C0 : PrawitzHCellSpec :=
  { hLo := ⟨207157, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨207157, 250000⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨13, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨83, 68719476736⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨6571733, 68719476736⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨100288421, 549755813888⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨300143893, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨431321519, 1099511627776⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨149747877, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2623, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2623, 8192⟩, tR := ⟨6971, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 20480⟩, tR := ⟨14769, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14769, 40960⟩, tR := ⟨3899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3899, 10240⟩, tR := ⟨1725, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1725, 4096⟩, tR := ⟨2363, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2363, 5120⟩, tR := ⟨10279, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10279, 20480⟩, tR := ⟨4277, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4277, 8192⟩, tR := ⟨5553, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5553, 10240⟩, tR := ⟨23039, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23039, 40960⟩, tR := ⟨11933, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11933, 20480⟩, tR := ⟨24693, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24693, 40960⟩, tR := ⟨319, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨319, 512⟩, tR := ⟨2617, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2617, 4096⟩, tR := ⟨703, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨703, 1024⟩, tR := ⟨1471, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1471, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1595, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1595, 2048⟩, tR := ⟨827, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨827, 1024⟩, tR := ⟨1713, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1713, 2048⟩, tR := ⟨443, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨443, 512⟩, tR := ⟨1831, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1831, 2048⟩, tR := ⟨945, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨945, 1024⟩, tR := ⟨1949, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1949, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 18 certificate on `[63/40, 317/200]`. -/
def prawitzN10To14Strip18 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨63, 40⟩
    rhoHi := ⟨317, 200⟩
    betaHiLo := ⟨207157, 250000⟩
    cells := [prawitzN10To14S18C0] }

/-- Strip 19, cell 0 (`ρ ∈ [317/200, 319/200]`, `Hstar ∈ [413039/500000, 1/1]`, 48 panels, max sharpened score ≤ 0.409621344 < 0.4097). -/
def prawitzN10To14S19C0 : PrawitzHCellSpec :=
  { hLo := ⟨413039, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨413039, 500000⟩
    c := ⟨61, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, (.const ⟨7, 274877906944⟩)) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨285, 1099511627776⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨661, 12800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨661, 12800⟩, tR := ⟨53, 800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨53, 800⟩, tR := ⟨207, 2560⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨611, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨611, 6400⟩, tR := ⟨1409, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1409, 12800⟩, tR := ⟨399, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨399, 3200⟩, tR := ⟨1783, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1783, 12800⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2157, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2157, 12800⟩, tR := ⟨293, 1600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨293, 1600⟩, tR := ⟨2531, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2531, 12800⟩, tR := ⟨1359, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨100313237, 1099511627776⟩)) },
      { tL := ⟨1359, 6400⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨69573587, 549755813888⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨773, 3200⟩, smooth := some ((.coord .right), .exact, (.const ⟨94052031, 549755813888⟩)) },
      { tL := ⟨773, 3200⟩, tR := ⟨3279, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨248583041, 1099511627776⟩)) },
      { tL := ⟨3279, 12800⟩, tR := ⟨1733, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨321979983, 1099511627776⟩)) },
      { tL := ⟨1733, 6400⟩, tR := ⟨3653, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨409678257, 1099511627776⟩)) },
      { tL := ⟨3653, 12800⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨513048593, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2627, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2627, 8192⟩, tR := ⟨6991, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6991, 20480⟩, tR := ⟨14829, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14829, 40960⟩, tR := ⟨3919, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3919, 10240⟩, tR := ⟨1737, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1737, 4096⟩, tR := ⟨2383, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2383, 5120⟩, tR := ⟨10379, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10379, 20480⟩, tR := ⟨4321, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4321, 8192⟩, tR := ⟨5613, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5613, 10240⟩, tR := ⟨23299, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23299, 40960⟩, tR := ⟨12073, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12073, 20480⟩, tR := ⟨24993, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24993, 40960⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨323, 512⟩, tR := ⟨2645, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2645, 4096⟩, tR := ⟨707, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨707, 1024⟩, tR := ⟨1475, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1475, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨799, 1024⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨415, 512⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 19 certificate on `[317/200, 319/200]`. -/
def prawitzN10To14Strip19 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨317, 200⟩
    rhoHi := ⟨319, 200⟩
    betaHiLo := ⟨413039, 500000⟩
    cells := [prawitzN10To14S19C0] }

/-- Strip 20, cell 0 (`ρ ∈ [319/200, 323/200]`, `Hstar ∈ [821013/1000000, 1/1]`, 131 panels, max sharpened score ≤ 0.409695551 < 0.4097). -/
def prawitzN10To14S20C0 : PrawitzHCellSpec :=
  { hLo := ⟨821013, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨821013, 1000000⟩
    c := ⟨61, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨299, 14336⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨299, 14336⟩, tR := ⟨841, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨267, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨257, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨2243, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2243, 71680⟩, tR := ⟨243, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨2617, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2617, 71680⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7199, 35840⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨7947, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7947, 35840⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨8321, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8321, 35840⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1739, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 7168⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨9069, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9069, 35840⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨18699, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨18699, 71680⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1349, 5120⟩, tR := ⟨19073, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨19073, 71680⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨19447, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨137701383, 549755813888⟩)) },
      { tL := ⟨19447, 71680⟩, tR := ⟨19821, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨160483053, 549755813888⟩)) },
      { tL := ⟨19821, 71680⟩, tR := ⟨577, 2048⟩, smooth := some ((.coord .right), .exact, (.const ⟨174649301, 549755813888⟩)) },
      { tL := ⟨577, 2048⟩, tR := ⟨20569, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨189674359, 549755813888⟩)) },
      { tL := ⟨20569, 71680⟩, tR := ⟨20943, 71680⟩, smooth := some ((.coord .right), .exact, (.const ⟨205584755, 549755813888⟩)) },
      { tL := ⟨20943, 71680⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨497906585, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25413, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25413, 81920⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨27087, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27087, 81920⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨28761, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28761, 81920⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨6087, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6087, 16384⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨32109, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32109, 81920⟩, tR := ⟨16473, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16473, 40960⟩, tR := ⟨33783, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33783, 81920⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨35457, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨35457, 81920⟩, tR := ⟨18147, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18147, 40960⟩, tR := ⟨37131, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨37131, 81920⟩, tR := ⟨7761, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7761, 16384⟩, tR := ⟨19821, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19821, 40960⟩, tR := ⟨40479, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40479, 81920⟩, tR := ⟨10329, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨42153, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨42153, 81920⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨43827, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨43827, 81920⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨45501, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨45501, 81920⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨9435, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9435, 16384⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨48849, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨48849, 81920⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨50523, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50523, 81920⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨1347, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1347, 2048⟩, tR := ⟨2757, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2757, 4096⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨2883, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2883, 4096⟩, tR := ⟨1473, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1473, 2048⟩, tR := ⟨3009, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3009, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨783, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨783, 1024⟩, tR := ⟨399, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨399, 512⟩, tR := ⟨813, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨813, 1024⟩, tR := ⟨207, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨207, 256⟩, tR := ⟨843, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨843, 1024⟩, tR := ⟨1701, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1701, 2048⟩, tR := ⟨429, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨429, 512⟩, tR := ⟨1731, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1731, 2048⟩, tR := ⟨873, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨873, 1024⟩, tR := ⟨1761, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1761, 2048⟩, tR := ⟨111, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨111, 128⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1791, 2048⟩, tR := ⟨903, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨903, 1024⟩, tR := ⟨1821, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1821, 2048⟩, tR := ⟨459, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨459, 512⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨933, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨933, 1024⟩, tR := ⟨1881, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1881, 2048⟩, tR := ⟨237, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨237, 256⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨963, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨963, 1024⟩, tR := ⟨489, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨489, 512⟩, tR := ⟨63, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨63, 64⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 20 certificate on `[319/200, 323/200]`. -/
def prawitzN10To14Strip20 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨319, 200⟩
    rhoHi := ⟨323, 200⟩
    betaHiLo := ⟨821013, 1000000⟩
    cells := [prawitzN10To14S20C0] }

/-- Strip 21, cell 0 (`ρ ∈ [323/200, 327/200]`, `Hstar ∈ [163199/200000, 1/1]`, 105 panels, max sharpened score ≤ 0.409694047 < 0.4097). -/
def prawitzN10To14S21C0 : PrawitzHCellSpec :=
  { hLo := ⟨163199, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨163199, 200000⟩
    c := ⟨61, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨747, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨747, 71680⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨467, 35840⟩, tR := ⟨1121, 71680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1121, 71680⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨617, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨617, 7168⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6451, 35840⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨7199, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7199, 35840⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7573, 35840⟩, tR := ⟨7947, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7947, 35840⟩, tR := ⟨8321, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8321, 35840⟩, tR := ⟨1739, 7168⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1739, 7168⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨9069, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9069, 35840⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1349, 5120⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨9817, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨345107835, 1099511627776⟩)) },
      { tL := ⟨9817, 35840⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨11767423, 34359738368⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨10191, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨410017335, 1099511627776⟩)) },
      { tL := ⟨10191, 35840⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨222779165, 549755813888⟩)) },
      { tL := ⟨5189, 17920⟩, tR := ⟨2113, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨241626107, 549755813888⟩)) },
      { tL := ⟨2113, 7168⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨130792851, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25403, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25403, 81920⟩, tR := ⟨2623, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2623, 8192⟩, tR := ⟨27057, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27057, 81920⟩, tR := ⟨6971, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 20480⟩, tR := ⟨28711, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28711, 81920⟩, tR := ⟨14769, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14769, 40960⟩, tR := ⟨6073, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6073, 16384⟩, tR := ⟨3899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3899, 10240⟩, tR := ⟨32019, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32019, 81920⟩, tR := ⟨16423, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16423, 40960⟩, tR := ⟨1725, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1725, 4096⟩, tR := ⟨18077, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18077, 40960⟩, tR := ⟨2363, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2363, 5120⟩, tR := ⟨19731, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19731, 40960⟩, tR := ⟨40289, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨40289, 81920⟩, tR := ⟨41943, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨41943, 81920⟩, tR := ⟨43597, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨43597, 81920⟩, tR := ⟨45251, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨45251, 81920⟩, tR := ⟨23039, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23039, 40960⟩, tR := ⟨9381, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9381, 16384⟩, tR := ⟨11933, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11933, 20480⟩, tR := ⟨48559, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨48559, 81920⟩, tR := ⟨24693, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24693, 40960⟩, tR := ⟨50213, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨50213, 81920⟩, tR := ⟨319, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨319, 512⟩, tR := ⟨2617, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2617, 4096⟩, tR := ⟨1341, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1341, 2048⟩, tR := ⟨2747, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2747, 4096⟩, tR := ⟨703, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨703, 1024⟩, tR := ⟨2877, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2877, 4096⟩, tR := ⟨1471, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1471, 2048⟩, tR := ⟨3007, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3007, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1565, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1565, 2048⟩, tR := ⟨797, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨797, 1024⟩, tR := ⟨1623, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1623, 2048⟩, tR := ⟨413, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨413, 512⟩, tR := ⟨1681, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1681, 2048⟩, tR := ⟨855, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨855, 1024⟩, tR := ⟨1739, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1739, 2048⟩, tR := ⟨221, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨221, 256⟩, tR := ⟨1797, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1797, 2048⟩, tR := ⟨913, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨913, 1024⟩, tR := ⟨1855, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1855, 2048⟩, tR := ⟨471, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨471, 512⟩, tR := ⟨1913, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1913, 2048⟩, tR := ⟨971, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨971, 1024⟩, tR := ⟨125, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨125, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 21 certificate on `[323/200, 327/200]`. -/
def prawitzN10To14Strip21 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨323, 200⟩
    rhoHi := ⟨327, 200⟩
    betaHiLo := ⟨163199, 200000⟩
    cells := [prawitzN10To14S21C0] }

/-- Strip 22, cell 0 (`ρ ∈ [327/200, 331/200]`, `Hstar ∈ [405511/500000, 1/1]`, 73 panels, max sharpened score ≤ 0.409694468 < 0.4097). -/
def prawitzN10To14S22C0 : PrawitzHCellSpec :=
  { hLo := ⟨405511, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨405511, 500000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨13, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1349, 5120⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨9817, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9817, 35840⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨514930665, 1099511627776⟩)) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨38003971, 68719476736⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25413, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25413, 81920⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨16473, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16473, 40960⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨18147, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18147, 40960⟩, tR := ⟨2373, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2373, 5120⟩, tR := ⟨19821, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19821, 40960⟩, tR := ⟨10329, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨1347, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1347, 2048⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨705, 1024⟩, tR := ⟨1473, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1473, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3193, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3193, 4096⟩, tR := ⟨1657, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1657, 2048⟩, tR := ⟨6749, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6749, 8192⟩, tR := ⟨3435, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3435, 4096⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨7233, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7233, 8192⟩, tR := ⟨3677, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3677, 4096⟩, tR := ⟨7475, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7475, 8192⟩, tR := ⟨1899, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1899, 2048⟩, tR := ⟨7717, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7717, 8192⟩, tR := ⟨3919, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3919, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 22 certificate on `[327/200, 331/200]`. -/
def prawitzN10To14Strip22 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨327, 200⟩
    rhoHi := ⟨331, 200⟩
    betaHiLo := ⟨405511, 500000⟩
    cells := [prawitzN10To14S22C0] }

/-- Strip 23, cell 0 (`ρ ∈ [331/200, 67/40]`, `Hstar ∈ [161219/200000, 1/1]`, 68 panels, max sharpened score ≤ 0.409684710 < 0.4097). -/
def prawitzN10To14S23C0 : PrawitzHCellSpec :=
  { hLo := ⟨161219, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨161219, 200000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨7, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨9817, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9817, 35840⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨569548845, 1099511627776⟩)) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨674105443, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2623, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2623, 8192⟩, tR := ⟨6971, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 20480⟩, tR := ⟨14769, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14769, 40960⟩, tR := ⟨3899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3899, 10240⟩, tR := ⟨16423, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16423, 40960⟩, tR := ⟨1725, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1725, 4096⟩, tR := ⟨18077, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18077, 40960⟩, tR := ⟨2363, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2363, 5120⟩, tR := ⟨19731, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19731, 40960⟩, tR := ⟨10279, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10279, 20480⟩, tR := ⟨4277, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4277, 8192⟩, tR := ⟨5553, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5553, 10240⟩, tR := ⟨23039, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23039, 40960⟩, tR := ⟨11933, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11933, 20480⟩, tR := ⟨24693, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24693, 40960⟩, tR := ⟨319, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨319, 512⟩, tR := ⟨2617, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2617, 4096⟩, tR := ⟨1341, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1341, 2048⟩, tR := ⟨703, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨703, 1024⟩, tR := ⟨1471, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1471, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3189, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3189, 4096⟩, tR := ⟨1653, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1653, 2048⟩, tR := ⟨3423, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3423, 4096⟩, tR := ⟨885, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨885, 1024⟩, tR := ⟨3657, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3657, 4096⟩, tR := ⟨1887, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1887, 2048⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨501, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨501, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 23 certificate on `[331/200, 67/40]`. -/
def prawitzN10To14Strip23 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨331, 200⟩
    rhoHi := ⟨67, 40⟩
    betaHiLo := ⟨161219, 200000⟩
    cells := [prawitzN10To14S23C0] }

/-- Strip 24, cell 0 (`ρ ∈ [67/40, 339/200]`, `Hstar ∈ [801213/1000000, 1/1]`, 67 panels, max sharpened score ≤ 0.409682939 < 0.4097). -/
def prawitzN10To14S24C0 : PrawitzHCellSpec :=
  { hLo := ⟨801213, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨801213, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨7, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨243, 7168⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨243, 7168⟩, tR := ⟨701, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨227, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨111, 2240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨1963, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1963, 35840⟩, tR := ⟨215, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨2337, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2337, 35840⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨2711, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2711, 35840⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨313459767, 549755813888⟩)) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨371775647, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2621, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2621, 8192⟩, tR := ⟨6961, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6961, 20480⟩, tR := ⟨14739, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14739, 40960⟩, tR := ⟨3889, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3889, 10240⟩, tR := ⟨16373, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16373, 40960⟩, tR := ⟨1719, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1719, 4096⟩, tR := ⟨18007, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18007, 40960⟩, tR := ⟨2353, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2353, 5120⟩, tR := ⟨19641, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19641, 40960⟩, tR := ⟨10229, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10229, 20480⟩, tR := ⟨4255, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4255, 8192⟩, tR := ⟨5523, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5523, 10240⟩, tR := ⟨22909, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22909, 40960⟩, tR := ⟨11863, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11863, 20480⟩, tR := ⟨24543, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24543, 40960⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨1335, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1335, 2048⟩, tR := ⟨701, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨701, 1024⟩, tR := ⟨1469, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1469, 2048⟩, tR := ⟨3005, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3005, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3185, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3185, 4096⟩, tR := ⟨1649, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1649, 2048⟩, tR := ⟨3411, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3411, 4096⟩, tR := ⟨881, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨881, 1024⟩, tR := ⟨3637, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3637, 4096⟩, tR := ⟨1875, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1875, 2048⟩, tR := ⟨3863, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3863, 4096⟩, tR := ⟨497, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨497, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 24 certificate on `[67/40, 339/200]`. -/
def prawitzN10To14Strip24 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨67, 40⟩
    rhoHi := ⟨339, 200⟩
    betaHiLo := ⟨801213, 1000000⟩
    cells := [prawitzN10To14S24C0] }

/-- Strip 25, cell 0 (`ρ ∈ [339/200, 343/200]`, `Hstar ∈ [99547/125000, 1/1]`, 57 panels, max sharpened score ≤ 0.409669267 < 0.4097). -/
def prawitzN10To14S25C0 : PrawitzHCellSpec :=
  { hLo := ⟨99547, 125000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨99547, 125000⟩
    c := ⟨59, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨7, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨41, 128⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨41, 128⟩, tR := ⟨109, 320⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨109, 320⟩, tR := ⟨231, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨231, 640⟩, tR := ⟨61, 160⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨61, 160⟩, tR := ⟨257, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨257, 640⟩, tR := ⟨27, 64⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27, 64⟩, tR := ⟨283, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨283, 640⟩, tR := ⟨37, 80⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨37, 80⟩, tR := ⟨309, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨309, 640⟩, tR := ⟨161, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 320⟩, tR := ⟨67, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨67, 128⟩, tR := ⟨87, 160⟩, smooth := some (.line, .exact) },
      { tL := ⟨87, 160⟩, tR := ⟨361, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨361, 640⟩, tR := ⟨187, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨187, 320⟩, tR := ⟨387, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨387, 640⟩, tR := ⟨5, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨5, 8⟩, tR := ⟨21, 32⟩, smooth := some (.curve, .exact) },
      { tL := ⟨21, 32⟩, tR := ⟨11, 16⟩, smooth := some (.curve, .exact) },
      { tL := ⟨11, 16⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .exact) },
      { tL := ⟨23, 32⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1595, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1595, 2048⟩, tR := ⟨827, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨827, 1024⟩, tR := ⟨1713, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1713, 2048⟩, tR := ⟨443, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨443, 512⟩, tR := ⟨1831, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1831, 2048⟩, tR := ⟨945, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨945, 1024⟩, tR := ⟨1949, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1949, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 25 certificate on `[339/200, 343/200]`. -/
def prawitzN10To14Strip25 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨339, 200⟩
    rhoHi := ⟨343, 200⟩
    betaHiLo := ⟨99547, 125000⟩
    cells := [prawitzN10To14S25C0] }

/-- Strip 26, cell 0 (`ρ ∈ [343/200, 347/200]`, `Hstar ∈ [395791/500000, 1/1]`, 58 panels, max sharpened score ≤ 0.409672927 < 0.4097). -/
def prawitzN10To14S26C0 : PrawitzHCellSpec :=
  { hLo := ⟨395791, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨395791, 500000⟩
    c := ⟨59, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨15, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨841, 35840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨841, 35840⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2621, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2621, 8192⟩, tR := ⟨6961, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6961, 20480⟩, tR := ⟨14739, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14739, 40960⟩, tR := ⟨3889, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3889, 10240⟩, tR := ⟨16373, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16373, 40960⟩, tR := ⟨1719, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1719, 4096⟩, tR := ⟨18007, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18007, 40960⟩, tR := ⟨2353, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2353, 5120⟩, tR := ⟨19641, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19641, 40960⟩, tR := ⟨10229, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10229, 20480⟩, tR := ⟨4255, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4255, 8192⟩, tR := ⟨5523, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5523, 10240⟩, tR := ⟨22909, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22909, 40960⟩, tR := ⟨11863, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11863, 20480⟩, tR := ⟨24543, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24543, 40960⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨2603, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2603, 4096⟩, tR := ⟨1335, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1335, 2048⟩, tR := ⟨701, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨701, 1024⟩, tR := ⟨1469, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1469, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1593, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1593, 2048⟩, tR := ⟨825, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨825, 1024⟩, tR := ⟨1707, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1707, 2048⟩, tR := ⟨441, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨441, 512⟩, tR := ⟨1821, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1821, 2048⟩, tR := ⟨939, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨939, 1024⟩, tR := ⟨1935, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1935, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 26 certificate on `[343/200, 347/200]`. -/
def prawitzN10To14Strip26 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨343, 200⟩
    rhoHi := ⟨347, 200⟩
    betaHiLo := ⟨395791, 500000⟩
    cells := [prawitzN10To14S26C0] }

/-- Strip 27, cell 0 (`ρ ∈ [347/200, 351/200]`, `Hstar ∈ [786833/1000000, 1/1]`, 54 panels, max sharpened score ≤ 0.409667866 < 0.4097). -/
def prawitzN10To14S27C0 : PrawitzHCellSpec :=
  { hLo := ⟨786833, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨786833, 1000000⟩
    c := ⟨58, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨427, 30720⟩, smooth := some (.line, .exact, (.const ⟨5, 274877906944⟩)) },
      { tL := ⟨427, 30720⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, (.const ⟨171, 1099511627776⟩)) },
      { tL := ⟨307, 15360⟩, tR := ⟨267, 10240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨247, 7680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨247, 7680⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨217, 3840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨217, 3840⟩, tR := ⟨211, 3072⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨211, 3072⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨1429, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1429, 15360⟩, tR := ⟨101, 960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨101, 960⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨199, 1536⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨199, 1536⟩, tR := ⟨2177, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2177, 15360⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2551, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2551, 15360⟩, tR := ⟨1369, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1369, 7680⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨389, 1920⟩, tR := ⟨3299, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3299, 15360⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨193, 768⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨193, 768⟩, tR := ⟨1349, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1349, 5120⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2117, 7680⟩, tR := ⟨4421, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4421, 15360⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨41, 128⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨41, 128⟩, tR := ⟨109, 320⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨109, 320⟩, tR := ⟨231, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨231, 640⟩, tR := ⟨61, 160⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨61, 160⟩, tR := ⟨257, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨257, 640⟩, tR := ⟨27, 64⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27, 64⟩, tR := ⟨283, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨283, 640⟩, tR := ⟨37, 80⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨37, 80⟩, tR := ⟨309, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨309, 640⟩, tR := ⟨161, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 320⟩, tR := ⟨67, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨67, 128⟩, tR := ⟨87, 160⟩, smooth := some (.line, .exact) },
      { tL := ⟨87, 160⟩, tR := ⟨361, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨361, 640⟩, tR := ⟨187, 320⟩, smooth := some (.line, .exact) },
      { tL := ⟨187, 320⟩, tR := ⟨387, 640⟩, smooth := some (.line, .exact) },
      { tL := ⟨387, 640⟩, tR := ⟨5, 8⟩, smooth := some (.line, .exact) },
      { tL := ⟨5, 8⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨11, 16⟩, smooth := some (.curve, .exact) },
      { tL := ⟨11, 16⟩, tR := ⟨23, 32⟩, smooth := some (.curve, .exact) },
      { tL := ⟨23, 32⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3191, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3191, 4096⟩, tR := ⟨1655, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1655, 2048⟩, tR := ⟨3429, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3429, 4096⟩, tR := ⟨887, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨887, 1024⟩, tR := ⟨3667, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3667, 4096⟩, tR := ⟨1893, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1893, 2048⟩, tR := ⟨503, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨503, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 27 certificate on `[347/200, 351/200]`. -/
def prawitzN10To14Strip27 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨347, 200⟩
    rhoHi := ⟨351, 200⟩
    betaHiLo := ⟨786833, 1000000⟩
    cells := [prawitzN10To14S27C0] }

/-- Strip 28, cell 0 (`ρ ∈ [351/200, 71/40]`, `Hstar ∈ [782127/1000000, 1/1]`, 54 panels, max sharpened score ≤ 0.409648018 < 0.4097). -/
def prawitzN10To14S28C0 : PrawitzHCellSpec :=
  { hLo := ⟨782127, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨782127, 1000000⟩
    c := ⟨58, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, (.const ⟨35, 1099511627776⟩)) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨359, 1099511627776⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨661, 12800⟩, tR := ⟨1509, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1509, 25600⟩, tR := ⟨53, 800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨53, 800⟩, tR := ⟨1883, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1883, 25600⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨611, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨611, 6400⟩, tR := ⟨1409, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1409, 12800⟩, tR := ⟨399, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨399, 3200⟩, tR := ⟨1783, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1783, 12800⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2157, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2157, 12800⟩, tR := ⟨293, 1600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨293, 1600⟩, tR := ⟨2531, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2531, 12800⟩, tR := ⟨1359, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1359, 6400⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨773, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨773, 3200⟩, tR := ⟨3279, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3279, 12800⟩, tR := ⟨1733, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1733, 6400⟩, tR := ⟨3653, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3653, 12800⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1311, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1311, 4096⟩, tR := ⟨3483, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3483, 10240⟩, tR := ⟨7377, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7377, 20480⟩, tR := ⟨1947, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1947, 5120⟩, tR := ⟨8199, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8199, 20480⟩, tR := ⟨861, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨861, 2048⟩, tR := ⟨9021, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9021, 20480⟩, tR := ⟨1179, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1179, 2560⟩, tR := ⟨9843, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9843, 20480⟩, tR := ⟨5127, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5127, 10240⟩, tR := ⟨2133, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2133, 4096⟩, tR := ⟨2769, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2769, 5120⟩, tR := ⟨11487, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11487, 20480⟩, tR := ⟨5949, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5949, 10240⟩, tR := ⟨12309, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12309, 20480⟩, tR := ⟨159, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨159, 256⟩, tR := ⟨1305, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1305, 2048⟩, tR := ⟨669, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨669, 1024⟩, tR := ⟨351, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨351, 512⟩, tR := ⟨735, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨735, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨797, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨797, 1024⟩, tR := ⟨413, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨413, 512⟩, tR := ⟨855, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨855, 1024⟩, tR := ⟨221, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨221, 256⟩, tR := ⟨913, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨913, 1024⟩, tR := ⟨471, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨471, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 28 certificate on `[351/200, 71/40]`. -/
def prawitzN10To14Strip28 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨351, 200⟩
    rhoHi := ⟨71, 40⟩
    betaHiLo := ⟨782127, 1000000⟩
    cells := [prawitzN10To14S28C0] }

/-- Strip 29, cell 0 (`ρ ∈ [71/40, 359/200]`, `Hstar ∈ [97183/125000, 1/1]`, 54 panels, max sharpened score ≤ 0.409635836 < 0.4097). -/
def prawitzN10To14S29C0 : PrawitzHCellSpec :=
  { hLo := ⟨97183, 125000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨97183, 125000⟩
    c := ⟨58, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨15, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨827, 549755813888⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨655, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨655, 2048⟩, tR := ⟨1739, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1739, 5120⟩, tR := ⟨3681, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3681, 10240⟩, tR := ⟨971, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨971, 2560⟩, tR := ⟨4087, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4087, 10240⟩, tR := ⟨429, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨429, 1024⟩, tR := ⟨4493, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4493, 10240⟩, tR := ⟨587, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨587, 1280⟩, tR := ⟨4899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4899, 10240⟩, tR := ⟨2551, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2551, 5120⟩, tR := ⟨1061, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1061, 2048⟩, tR := ⟨1377, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1377, 2560⟩, tR := ⟨5711, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5711, 10240⟩, tR := ⟨2957, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2957, 5120⟩, tR := ⟨6117, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6117, 10240⟩, tR := ⟨79, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨79, 128⟩, tR := ⟨333, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨333, 512⟩, tR := ⟨175, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨175, 256⟩, tR := ⟨367, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨367, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨199, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨199, 256⟩, tR := ⟨103, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨103, 128⟩, tR := ⟨213, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨213, 256⟩, tR := ⟨55, 64⟩, smooth := some (.curve, .upper) },
      { tL := ⟨55, 64⟩, tR := ⟨227, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨227, 256⟩, tR := ⟨117, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨117, 128⟩, tR := ⟨241, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨241, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 29 certificate on `[71/40, 359/200]`. -/
def prawitzN10To14Strip29 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨71, 40⟩
    rhoHi := ⟨359, 200⟩
    betaHiLo := ⟨97183, 125000⟩
    cells := [prawitzN10To14S29C0] }

/-- Strip 30, cell 0 (`ρ ∈ [359/200, 363/200]`, `Hstar ∈ [193211/250000, 1/1]`, 51 panels, max sharpened score ≤ 0.409679909 < 0.4097). -/
def prawitzN10To14S30C0 : PrawitzHCellSpec :=
  { hLo := ⟨193211, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨193211, 250000⟩
    c := ⟨57, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨15, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨1567, 1099511627776⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2623, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2623, 8192⟩, tR := ⟨6971, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6971, 20480⟩, tR := ⟨14769, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14769, 40960⟩, tR := ⟨3899, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3899, 10240⟩, tR := ⟨16423, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16423, 40960⟩, tR := ⟨1725, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1725, 4096⟩, tR := ⟨2363, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2363, 5120⟩, tR := ⟨19731, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19731, 40960⟩, tR := ⟨10279, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10279, 20480⟩, tR := ⟨4277, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4277, 8192⟩, tR := ⟨5553, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5553, 10240⟩, tR := ⟨23039, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23039, 40960⟩, tR := ⟨11933, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11933, 20480⟩, tR := ⟨24693, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24693, 40960⟩, tR := ⟨319, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨319, 512⟩, tR := ⟨2617, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2617, 4096⟩, tR := ⟨703, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨703, 1024⟩, tR := ⟨1471, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1471, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3189, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3189, 4096⟩, tR := ⟨1653, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1653, 2048⟩, tR := ⟨3423, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3423, 4096⟩, tR := ⟨885, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨885, 1024⟩, tR := ⟨3657, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3657, 4096⟩, tR := ⟨1887, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1887, 2048⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 30 certificate on `[359/200, 363/200]`. -/
def prawitzN10To14Strip30 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨359, 200⟩
    rhoHi := ⟨363, 200⟩
    betaHiLo := ⟨193211, 250000⟩
    cells := [prawitzN10To14S30C0] }

/-- Strip 31, cell 0 (`ρ ∈ [363/200, 367/200]`, `Hstar ∈ [153653/200000, 1/1]`, 52 panels, max sharpened score ≤ 0.409642949 < 0.4097). -/
def prawitzN10To14S31C0 : PrawitzHCellSpec :=
  { hLo := ⟨153653, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨153653, 200000⟩
    c := ⟨57, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨427, 30720⟩, smooth := some (.line, .exact, (.const ⟨11, 549755813888⟩)) },
      { tL := ⟨427, 30720⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, (.const ⟨189, 1099511627776⟩)) },
      { tL := ⟨307, 15360⟩, tR := ⟨267, 10240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨267, 10240⟩, tR := ⟨247, 7680⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨247, 7680⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨217, 3840⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨217, 3840⟩, tR := ⟨211, 3072⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨211, 3072⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨1429, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1429, 15360⟩, tR := ⟨101, 960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨101, 960⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨199, 1536⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨199, 1536⟩, tR := ⟨2177, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2177, 15360⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨2551, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2551, 15360⟩, tR := ⟨1369, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1369, 7680⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨195, 1024⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨389, 1920⟩, tR := ⟨3299, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3299, 15360⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨3673, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3673, 15360⟩, tR := ⟨193, 768⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨193, 768⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2117, 7680⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2621, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2621, 8192⟩, tR := ⟨6961, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6961, 20480⟩, tR := ⟨14739, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14739, 40960⟩, tR := ⟨3889, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3889, 10240⟩, tR := ⟨16373, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16373, 40960⟩, tR := ⟨1719, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1719, 4096⟩, tR := ⟨18007, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18007, 40960⟩, tR := ⟨2353, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2353, 5120⟩, tR := ⟨19641, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19641, 40960⟩, tR := ⟨10229, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10229, 20480⟩, tR := ⟨4255, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4255, 8192⟩, tR := ⟨5523, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5523, 10240⟩, tR := ⟨22909, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22909, 40960⟩, tR := ⟨11863, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11863, 20480⟩, tR := ⟨24543, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24543, 40960⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨1335, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1335, 2048⟩, tR := ⟨701, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨701, 1024⟩, tR := ⟨1469, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1469, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1593, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1593, 2048⟩, tR := ⟨825, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨825, 1024⟩, tR := ⟨1707, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1707, 2048⟩, tR := ⟨441, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨441, 512⟩, tR := ⟨1821, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1821, 2048⟩, tR := ⟨939, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨939, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 31 certificate on `[363/200, 367/200]`. -/
def prawitzN10To14Strip31 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨363, 200⟩
    rhoHi := ⟨367, 200⟩
    betaHiLo := ⟨153653, 200000⟩
    cells := [prawitzN10To14S31C0] }

/-- Strip 32, cell 0 (`ρ ∈ [367/200, 371/200]`, `Hstar ∈ [763729/1000000, 1/1]`, 52 panels, max sharpened score ≤ 0.409694334 < 0.4097). -/
def prawitzN10To14S32C0 : PrawitzHCellSpec :=
  { hLo := ⟨763729, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨763729, 1000000⟩
    c := ⟨57, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 68719476736⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨863, 549755813888⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2619, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2619, 8192⟩, tR := ⟨6951, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6951, 20480⟩, tR := ⟨14709, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14709, 40960⟩, tR := ⟨3879, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3879, 10240⟩, tR := ⟨16323, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16323, 40960⟩, tR := ⟨1713, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1713, 4096⟩, tR := ⟨17937, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17937, 40960⟩, tR := ⟨2343, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2343, 5120⟩, tR := ⟨19551, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19551, 40960⟩, tR := ⟨10179, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10179, 20480⟩, tR := ⟨4233, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4233, 8192⟩, tR := ⟨5493, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5493, 10240⟩, tR := ⟨22779, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22779, 40960⟩, tR := ⟨11793, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11793, 20480⟩, tR := ⟨24393, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24393, 40960⟩, tR := ⟨315, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨315, 512⟩, tR := ⟨1329, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1329, 2048⟩, tR := ⟨699, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨699, 1024⟩, tR := ⟨1467, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1467, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1591, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1591, 2048⟩, tR := ⟨823, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨823, 1024⟩, tR := ⟨1701, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1701, 2048⟩, tR := ⟨439, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨439, 512⟩, tR := ⟨1811, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1811, 2048⟩, tR := ⟨1921, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1921, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 32 certificate on `[367/200, 371/200]`. -/
def prawitzN10To14Strip32 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨367, 200⟩
    rhoHi := ⟨371, 200⟩
    betaHiLo := ⟨763729, 1000000⟩
    cells := [prawitzN10To14S32C0] }

/-- Strip 33, cell 0 (`ρ ∈ [371/200, 15/8]`, `Hstar ∈ [759233/1000000, 1/1]`, 50 panels, max sharpened score ≤ 0.409693984 < 0.4097). -/
def prawitzN10To14S33C0 : PrawitzHCellSpec :=
  { hLo := ⟨759233, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨759233, 1000000⟩
    c := ⟨56, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨813, 549755813888⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1311, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1311, 4096⟩, tR := ⟨3483, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3483, 10240⟩, tR := ⟨7377, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7377, 20480⟩, tR := ⟨1947, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1947, 5120⟩, tR := ⟨8199, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8199, 20480⟩, tR := ⟨861, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨861, 2048⟩, tR := ⟨1179, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1179, 2560⟩, tR := ⟨9843, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9843, 20480⟩, tR := ⟨5127, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5127, 10240⟩, tR := ⟨2133, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2133, 4096⟩, tR := ⟨2769, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2769, 5120⟩, tR := ⟨11487, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11487, 20480⟩, tR := ⟨5949, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5949, 10240⟩, tR := ⟨12309, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12309, 20480⟩, tR := ⟨159, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨159, 256⟩, tR := ⟨1305, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1305, 2048⟩, tR := ⟨351, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨351, 512⟩, tR := ⟨735, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨735, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨797, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨797, 1024⟩, tR := ⟨413, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨413, 512⟩, tR := ⟨855, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨855, 1024⟩, tR := ⟨221, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨221, 256⟩, tR := ⟨913, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨913, 1024⟩, tR := ⟨471, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨471, 512⟩, tR := ⟨971, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨971, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 33 certificate on `[371/200, 15/8]`. -/
def prawitzN10To14Strip33 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨371, 200⟩
    rhoHi := ⟨15, 8⟩
    betaHiLo := ⟨759233, 1000000⟩
    cells := [prawitzN10To14S33C0] }

/-- Full 34-strip / 34-cell cover certificate for `ns = [10, 11, 12, 13, 14]` on `ρ ∈ [71/50, 15/8]`. -/
def prawitzN10To14Cover : PrawitzCoverSpec :=
  { ns := [10, 11, 12, 13, 14]
    rhoStart := ⟨71, 50⟩
    rhoEnd := ⟨15, 8⟩
    eps := prawitzDefaultEps
    target := prawitzFourierTarget
    strips := [prawitzN10To14Strip00, prawitzN10To14Strip01, prawitzN10To14Strip02, prawitzN10To14Strip03, prawitzN10To14Strip04, prawitzN10To14Strip05, prawitzN10To14Strip06, prawitzN10To14Strip07, prawitzN10To14Strip08, prawitzN10To14Strip09, prawitzN10To14Strip10, prawitzN10To14Strip11, prawitzN10To14Strip12, prawitzN10To14Strip13, prawitzN10To14Strip14, prawitzN10To14Strip15, prawitzN10To14Strip16, prawitzN10To14Strip17, prawitzN10To14Strip18, prawitzN10To14Strip19, prawitzN10To14Strip20, prawitzN10To14Strip21, prawitzN10To14Strip22, prawitzN10To14Strip23, prawitzN10To14Strip24, prawitzN10To14Strip25, prawitzN10To14Strip26, prawitzN10To14Strip27, prawitzN10To14Strip28, prawitzN10To14Strip29, prawitzN10To14Strip30, prawitzN10To14Strip31, prawitzN10To14Strip32, prawitzN10To14Strip33] }

end BerryEsseen
