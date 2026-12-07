module

public import BerryEsseen.Certificates.PrawitzCellData

/-!
# Prawitz Certificate Data for n = 15..19 on [33/25, 19/10]

Generated deterministically from `HIGHRHO14_19_UNCONDITIONAL_PLAN_V1`
(schedule SHA-256 `acea3df73cabb525714a633ddea7f3d51411ac117e5cfbb6ab655fc772d759fd`).

Contains pure finite certificate data only (`PrawitzHCellSpec`,
`PrawitzRhoStripSpec`, `PrawitzCoverSpec`), importing solely
`BerryEsseen.Certificates.PrawitzCellData`.
-/

@[expose] public section

namespace BerryEsseen

/-- Strip 00, cell 0 (`ρ ∈ [33/25, 331/250]`, `Hstar ∈ [899487/1000000, 1/1]`, 128 panels, max sharpened score ≤ 0.409695894 < 0.4097). -/
def prawitzN15To19S00C0 : PrawitzHCellSpec :=
  { hLo := ⟨899487, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨899487, 1000000⟩
    c := ⟨68, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 2048⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 2048⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨3271, 307200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3271, 307200⟩, tR := ⟨2071, 153600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2071, 153600⟩, tR := ⟨1671, 102400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1671, 102400⟩, tR := ⟨1471, 76800⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1471, 76800⟩, tR := ⟨1351, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1351, 61440⟩, tR := ⟨1271, 51200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1271, 51200⟩, tR := ⟨8497, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8497, 307200⟩, tR := ⟨1171, 38400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1171, 38400⟩, tR := ⟨3413, 102400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3413, 102400⟩, tR := ⟨1111, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1111, 30720⟩, tR := ⟨11981, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11981, 307200⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨13723, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨13723, 307200⟩, tR := ⟨7297, 153600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7297, 153600⟩, tR := ⟨1031, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1031, 20480⟩, tR := ⟨1021, 19200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1021, 19200⟩, tR := ⟨17207, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨17207, 307200⟩, tR := ⟨3013, 51200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3013, 51200⟩, tR := ⟨18949, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨18949, 307200⟩, tR := ⟨991, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨991, 15360⟩, tR := ⟨6897, 102400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6897, 102400⟩, tR := ⟨10781, 153600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10781, 153600⟩, tR := ⟨22433, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨22433, 307200⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨967, 12288⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨967, 12288⟩, tR := ⟨8639, 102400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8639, 102400⟩, tR := ⟨27659, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨27659, 307200⟩, tR := ⟨29401, 307200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨29401, 307200⟩, tR := ⟨10381, 102400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10381, 102400⟩, tR := ⟨16007, 153600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16007, 153600⟩, tR := ⟨6577, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6577, 61440⟩, tR := ⟨2813, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2813, 25600⟩, tR := ⟨34627, 307200⟩, smooth := some ((.coord .right), .exact, (.const ⟨450945, 549755813888⟩)) },
      { tL := ⟨34627, 307200⟩, tR := ⟨17749, 153600⟩, smooth := some ((.coord .right), .exact, (.const ⟨125903, 137438953472⟩)) },
      { tL := ⟨17749, 153600⟩, tR := ⟨12123, 102400⟩, smooth := some ((.coord .right), .exact, (.const ⟨560047, 549755813888⟩)) },
      { tL := ⟨12123, 102400⟩, tR := ⟨931, 7680⟩, smooth := some ((.coord .right), .exact, (.const ⟨1240523, 1099511627776⟩)) },
      { tL := ⟨931, 7680⟩, tR := ⟨38111, 307200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1368477, 1099511627776⟩)) },
      { tL := ⟨38111, 307200⟩, tR := ⟨6497, 51200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1503861, 1099511627776⟩)) },
      { tL := ⟨6497, 51200⟩, tR := ⟨39853, 307200⟩, smooth := some ((.coord .right), .exact, (.const ⟨868153, 549755813888⟩)) },
      { tL := ⟨39853, 307200⟩, tR := ⟨10181, 76800⟩, smooth := some ((.coord .right), .exact, (.const ⟨1029499, 549755813888⟩)) },
      { tL := ⟨10181, 76800⟩, tR := ⟨2773, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2773, 20480⟩, tR := ⟨21233, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨21233, 153600⟩, tR := ⟨43337, 307200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨43337, 307200⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨921, 6400⟩, tR := ⟨919, 6144⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨919, 6144⟩, tR := ⟨11923, 76800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11923, 76800⟩, tR := ⟨8239, 51200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8239, 51200⟩, tR := ⟨6397, 38400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6397, 38400⟩, tR := ⟨26459, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨26459, 153600⟩, tR := ⟨911, 5120⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨911, 5120⟩, tR := ⟨28201, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨28201, 153600⟩, tR := ⟨1817, 9600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1817, 9600⟩, tR := ⟨9981, 51200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9981, 51200⟩, tR := ⟨15407, 76800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨15407, 76800⟩, tR := ⟨6337, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6337, 30720⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2713, 12800⟩, tR := ⟨33427, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨33427, 153600⟩, tR := ⟨17149, 76800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨17149, 76800⟩, tR := ⟨11723, 51200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11723, 51200⟩, tR := ⟨901, 3840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨901, 3840⟩, tR := ⟨36911, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨36911, 153600⟩, tR := ⟨6297, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6297, 25600⟩, tR := ⟨38653, 153600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨38653, 153600⟩, tR := ⟨9881, 38400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9881, 38400⟩, tR := ⟨20633, 76800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨20633, 76800⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨29801, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨29801, 102400⟩, tR := ⟨3093, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3093, 10240⟩, tR := ⟨32059, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32059, 102400⟩, tR := ⟨8297, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8297, 25600⟩, tR := ⟨34317, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨34317, 102400⟩, tR := ⟨17723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17723, 51200⟩, tR := ⟨1463, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1463, 4096⟩, tR := ⟨4713, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4713, 12800⟩, tR := ⟨19981, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19981, 51200⟩, tR := ⟨2111, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2111, 5120⟩, tR := ⟨22239, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨22239, 51200⟩, tR := ⟨2921, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2921, 6400⟩, tR := ⟨24497, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨24497, 51200⟩, tR := ⟨12813, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12813, 25600⟩, tR := ⟨5351, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5351, 10240⟩, tR := ⟨6971, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6971, 12800⟩, tR := ⟨56897, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨56897, 102400⟩, tR := ⟨29013, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨29013, 51200⟩, tR := ⟨11831, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11831, 20480⟩, tR := ⟨15071, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15071, 25600⟩, tR := ⟨61413, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨61413, 102400⟩, tR := ⟨31271, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31271, 51200⟩, tR := ⟨63671, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨63671, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨693, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨723, 1024⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨753, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨753, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6269, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6269, 8192⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3197, 4096⟩, tR := ⟨6519, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6519, 8192⟩, tR := ⟨13163, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13163, 16384⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1661, 2048⟩, tR := ⟨13413, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13413, 16384⟩, tR := ⟨6769, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6769, 8192⟩, tR := ⟨13663, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13663, 16384⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3447, 4096⟩, tR := ⟨13913, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13913, 16384⟩, tR := ⟨7019, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7019, 8192⟩, tR := ⟨14163, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨14163, 16384⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨893, 1024⟩, tR := ⟨14413, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨14413, 16384⟩, tR := ⟨7269, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨7269, 8192⟩, tR := ⟨14663, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨14663, 16384⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨14913, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14913, 16384⟩, tR := ⟨7519, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7519, 8192⟩, tR := ⟨15163, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15163, 16384⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨15413, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15413, 16384⟩, tR := ⟨7769, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7769, 8192⟩, tR := ⟨15663, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15663, 16384⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 00 certificate on `[33/25, 331/250]`. -/
def prawitzN15To19Strip00 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨33, 25⟩
    rhoHi := ⟨331, 250⟩
    betaHiLo := ⟨899487, 1000000⟩
    cells := [prawitzN15To19S00C0] }

/-- Strip 01, cell 0 (`ρ ∈ [331/250, 166/125]`, `Hstar ∈ [28073/31250, 1/1]`, 95 panels, max sharpened score ≤ 0.409695419 < 0.4097). -/
def prawitzN15To19S01C0 : PrawitzHCellSpec :=
  { hLo := ⟨28073, 31250⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨28073, 31250⟩
    c := ⟨68, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨3671, 358400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨3671, 358400⟩, tR := ⟨2271, 179200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2271, 179200⟩, tR := ⟨5413, 358400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨5413, 358400⟩, tR := ⟨1571, 89600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1571, 89600⟩, tR := ⟨1431, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1431, 71680⟩, tR := ⟨4013, 179200⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨941, 8960⟩, tR := ⟨38511, 358400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨38511, 358400⟩, tR := ⟨2813, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2813, 25600⟩, tR := ⟨10281, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1125779, 1099511627776⟩)) },
      { tL := ⟨10281, 89600⟩, tR := ⟨21433, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1356623, 1099511627776⟩)) },
      { tL := ⟨21433, 179200⟩, tR := ⟨697, 5600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1615957, 1099511627776⟩)) },
      { tL := ⟨697, 5600⟩, tR := ⟨927, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨237997, 137438953472⟩)) },
      { tL := ⟨927, 7168⟩, tR := ⟨12023, 89600⟩, smooth := some ((.coord .right), .exact, (.const ⟨1135013, 549755813888⟩)) },
      { tL := ⟨12023, 89600⟩, tR := ⟨24917, 179200⟩, smooth := some ((.coord .right), .exact, (.const ⟨1502157, 549755813888⟩)) },
      { tL := ⟨24917, 179200⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨921, 6400⟩, tR := ⟨26659, 179200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨26659, 179200⟩, tR := ⟨2753, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2753, 17920⟩, tR := ⟨3659, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3659, 22400⟩, tR := ⟨15507, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨15507, 89600⟩, tR := ⟨8189, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8189, 44800⟩, tR := ⟨17249, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨17249, 89600⟩, tR := ⟨453, 2240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨453, 2240⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2713, 12800⟩, tR := ⟨9931, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9931, 44800⟩, tR := ⟨20733, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨20733, 89600⟩, tR := ⟨5401, 22400⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5401, 22400⟩, tR := ⟨899, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨899, 3584⟩, tR := ⟨11673, 44800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11673, 44800⟩, tR := ⟨24217, 89600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨24217, 89600⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨119179, 409600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨119179, 409600⟩, tR := ⟨12367, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12367, 40960⟩, tR := ⟨128161, 409600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨128161, 409600⟩, tR := ⟨33163, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨33163, 102400⟩, tR := ⟨70817, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨70817, 204800⟩, tR := ⟨18827, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18827, 51200⟩, tR := ⟨79799, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨79799, 204800⟩, tR := ⟨8429, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8429, 20480⟩, tR := ⟨88781, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨88781, 204800⟩, tR := ⟨11659, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨11659, 25600⟩, tR := ⟨97763, 204800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨97763, 204800⟩, tR := ⟨51127, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨51127, 102400⟩, tR := ⟨21349, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨21349, 40960⟩, tR := ⟨27809, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨27809, 51200⟩, tR := ⟨115727, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨115727, 204800⟩, tR := ⟨47189, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨47189, 81920⟩, tR := ⟨60109, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨60109, 102400⟩, tR := ⟨244927, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨244927, 409600⟩, tR := ⟨124709, 204800⟩, smooth := some (.line, .exact) },
      { tL := ⟨124709, 204800⟩, tR := ⟨253909, 409600⟩, smooth := some (.line, .exact) },
      { tL := ⟨253909, 409600⟩, tR := ⟨323, 512⟩, smooth := some (.line, .exact) },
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

/-- Closed `ρ`-strip 01 certificate on `[331/250, 166/125]`. -/
def prawitzN15To19Strip01 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨331, 250⟩
    rhoHi := ⟨166, 125⟩
    betaHiLo := ⟨28073, 31250⟩
    cells := [prawitzN15To19S01C0] }

/-- Strip 02, cell 0 (`ρ ∈ [166/125, 333/250]`, `Hstar ∈ [897187/1000000, 1/1]`, 89 panels, max sharpened score ≤ 0.409692792 < 0.4097). -/
def prawitzN15To19S02C0 : PrawitzHCellSpec :=
  { hLo := ⟨897187, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨897187, 1000000⟩
    c := ⟨67, 25⟩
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
      { tL := ⟨327, 17920⟩, tR := ⟨299, 14336⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨299, 14336⟩, tR := ⟨841, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨3833, 35840⟩, tR := ⟨7853, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7853, 71680⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, (.const ⟨615105, 549755813888⟩)) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨93571, 68719476736⟩)) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨899521, 549755813888⟩)) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨2136293, 1099511627776⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨1278249, 549755813888⟩)) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨3422199, 1099511627776⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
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
      { tL := ⟨3, 10⟩, tR := ⟨3181, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3181, 10240⟩, tR := ⟨329, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨329, 1024⟩, tR := ⟨877, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨877, 2560⟩, tR := ⟨1863, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1863, 5120⟩, tR := ⟨493, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨493, 1280⟩, tR := ⟨2081, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2081, 5120⟩, tR := ⟨219, 512⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨2299, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2299, 5120⟩, tR := ⟨2517, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2517, 5120⟩, tR := ⟨1313, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 2560⟩, tR := ⟨547, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨547, 1024⟩, tR := ⟨711, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨711, 1280⟩, tR := ⟨2953, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2953, 5120⟩, tR := ⟨1531, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1531, 2560⟩, tR := ⟨6233, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6233, 10240⟩, tR := ⟨3171, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3171, 5120⟩, tR := ⟨6451, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6451, 10240⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨171, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨171, 256⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨377, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨377, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨12543, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨12543, 16384⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 02 certificate on `[166/125, 333/250]`. -/
def prawitzN15To19Strip02 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨166, 125⟩
    rhoHi := ⟨333, 250⟩
    betaHiLo := ⟨897187, 1000000⟩
    cells := [prawitzN15To19S02C0] }

/-- Strip 03, cell 0 (`ρ ∈ [333/250, 669/500]`, `Hstar ∈ [223867/250000, 1/1]`, 155 panels, max sharpened score ≤ 0.409696375 < 0.4097). -/
def prawitzN15To19S03C0 : PrawitzHCellSpec :=
  { hLo := ⟨223867, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨223867, 250000⟩
    c := ⟨67, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 2048⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 2048⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨13, 2048⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨13, 2048⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨1147, 122880⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1147, 122880⟩, tR := ⟨667, 61440⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨667, 61440⟩, tR := ⟨507, 40960⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨507, 40960⟩, tR := ⟨427, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨427, 30720⟩, tR := ⟨379, 24576⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨379, 24576⟩, tR := ⟨347, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨347, 20480⟩, tR := ⟨2269, 122880⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2269, 122880⟩, tR := ⟨307, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨307, 15360⟩, tR := ⟨881, 40960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨881, 40960⟩, tR := ⟨283, 12288⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨2297, 30720⟩, tR := ⟨4781, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4781, 61440⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨1031, 12288⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1031, 12288⟩, tR := ⟨2671, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2671, 30720⟩, tR := ⟨1843, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1843, 20480⟩, tR := ⟨1429, 15360⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1429, 15360⟩, tR := ⟨5903, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5903, 61440⟩, tR := ⟨203, 2048⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨203, 2048⟩, tR := ⟨6277, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6277, 61440⟩, tR := ⟨101, 960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨101, 960⟩, tR := ⟨2217, 20480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2217, 20480⟩, tR := ⟨3419, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3419, 30720⟩, tR := ⟨1405, 12288⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1405, 12288⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨14611, 122880⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨14611, 122880⟩, tR := ⟨7399, 61440⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7399, 61440⟩, tR := ⟨999, 8192⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨999, 8192⟩, tR := ⟨3793, 30720⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3793, 30720⟩, tR := ⟨15359, 122880⟩, smooth := some ((.coord .right), .exact, (.const ⟨1439355, 1099511627776⟩)) },
      { tL := ⟨15359, 122880⟩, tR := ⟨2591, 20480⟩, smooth := some ((.coord .right), .exact, (.const ⟨757991, 549755813888⟩)) },
      { tL := ⟨2591, 20480⟩, tR := ⟨15733, 122880⟩, smooth := some ((.coord .right), .exact, (.const ⟨1595023, 1099511627776⟩)) },
      { tL := ⟨15733, 122880⟩, tR := ⟨199, 1536⟩, smooth := some ((.coord .right), .exact, (.const ⟨1676461, 1099511627776⟩)) },
      { tL := ⟨199, 1536⟩, tR := ⟨5369, 40960⟩, smooth := some ((.coord .right), .exact, (.const ⟨880139, 549755813888⟩)) },
      { tL := ⟨5369, 40960⟩, tR := ⟨8147, 61440⟩, smooth := some ((.coord .right), .exact, (.const ⟨923225, 549755813888⟩)) },
      { tL := ⟨8147, 61440⟩, tR := ⟨1389, 10240⟩, smooth := some ((.coord .right), .exact, (.const ⟨276177, 137438953472⟩)) },
      { tL := ⟨1389, 10240⟩, tR := ⟨8521, 61440⟩, smooth := some ((.coord .right), .exact, (.const ⟨2615323, 1099511627776⟩)) },
      { tL := ⟨8521, 61440⟩, tR := ⟨2177, 15360⟩, smooth := some ((.coord .right), .exact, (.const ⟨3102697, 1099511627776⟩)) },
      { tL := ⟨2177, 15360⟩, tR := ⟨593, 4096⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨593, 4096⟩, tR := ⟨4541, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4541, 30720⟩, tR := ⟨9269, 61440⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9269, 61440⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨197, 1280⟩, tR := ⟨9643, 61440⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9643, 61440⟩, tR := ⟨983, 6144⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨983, 6144⟩, tR := ⟨2551, 15360⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2551, 15360⟩, tR := ⟨1763, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1763, 10240⟩, tR := ⟨1369, 7680⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1369, 7680⟩, tR := ⟨5663, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5663, 30720⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨195, 1024⟩, tR := ⟨6037, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6037, 30720⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨389, 1920⟩, tR := ⟨2137, 10240⟩, smooth := some ((.coord .right), .exact, .left) },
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
      { tL := ⟨2117, 7680⟩, tR := ⟨577, 2048⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨577, 2048⟩, tR := ⟨11727, 40960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11727, 40960⟩, tR := ⟨5957, 20480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5957, 20480⟩, tR := ⟨9029, 30720⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨9029, 30720⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨25443, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨25443, 81920⟩, tR := ⟨2631, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2631, 8192⟩, tR := ⟨27177, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨27177, 81920⟩, tR := ⟨7011, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7011, 20480⟩, tR := ⟨28911, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨28911, 81920⟩, tR := ⟨14889, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14889, 40960⟩, tR := ⟨6129, 16384⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6129, 16384⟩, tR := ⟨3939, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3939, 10240⟩, tR := ⟨32379, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32379, 81920⟩, tR := ⟨16623, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16623, 40960⟩, tR := ⟨1749, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 4096⟩, tR := ⟨18357, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨18357, 40960⟩, tR := ⟨2403, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2403, 5120⟩, tR := ⟨20091, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨20091, 40960⟩, tR := ⟨10479, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10479, 20480⟩, tR := ⟨42783, 81920⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨42783, 81920⟩, tR := ⟨4365, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4365, 8192⟩, tR := ⟨44517, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨44517, 81920⟩, tR := ⟨5673, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5673, 10240⟩, tR := ⟨46251, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨46251, 81920⟩, tR := ⟨23559, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23559, 40960⟩, tR := ⟨9597, 16384⟩, smooth := some (.line, .exact) },
      { tL := ⟨9597, 16384⟩, tR := ⟨12213, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12213, 20480⟩, tR := ⟨49719, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨49719, 81920⟩, tR := ⟨25293, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25293, 40960⟩, tR := ⟨51453, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨51453, 81920⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨1365, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1365, 2048⟩, tR := ⟨2787, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2787, 4096⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨2901, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2901, 4096⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3015, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3015, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨24831, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨24831, 32768⟩, tR := ⟨12543, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨12543, 16384⟩, tR := ⟨25341, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨25341, 32768⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6399, 8192⟩, tR := ⟨25851, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨25851, 32768⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨26361, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨26361, 32768⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨26871, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨26871, 32768⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13563, 16384⟩, tR := ⟨27381, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨27381, 32768⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6909, 8192⟩, tR := ⟨27891, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨27891, 32768⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨14073, 16384⟩, tR := ⟨28401, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨28401, 32768⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1791, 2048⟩, tR := ⟨28911, 32768⟩, smooth := some (.curve, .exact) },
      { tL := ⟨28911, 32768⟩, tR := ⟨58077, 65536⟩, smooth := some (.curve, .exact) },
      { tL := ⟨58077, 65536⟩, tR := ⟨58587, 65536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨58587, 65536⟩, tR := ⟨59097, 65536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨59097, 65536⟩, tR := ⟨59607, 65536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨59607, 65536⟩, tR := ⟨60117, 65536⟩, smooth := some (.curve, .upper) },
      { tL := ⟨60117, 65536⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨15093, 16384⟩, tR := ⟨30441, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30441, 32768⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨30951, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨30951, 32768⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨31461, 32768⟩, smooth := some (.curve, .upper) },
      { tL := ⟨31461, 32768⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 03 certificate on `[333/250, 669/500]`. -/
def prawitzN15To19Strip03 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨333, 250⟩
    rhoHi := ⟨669, 500⟩
    betaHiLo := ⟨223867, 250000⟩
    cells := [prawitzN15To19S03C0] }

/-- Strip 04, cell 0 (`ρ ∈ [669/500, 671/500]`, `Hstar ∈ [223581/250000, 1/1]`, 69 panels, max sharpened score ≤ 0.409693543 < 0.4097). -/
def prawitzN15To19S04C0 : PrawitzHCellSpec :=
  { hLo := ⟨223581, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨223581, 250000⟩
    c := ⟨67, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨7, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨3, 68719476736⟩)) },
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
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1353865, 1099511627776⟩)) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨206585, 137438953472⟩)) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨498105, 274877906944⟩)) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1187051, 549755813888⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨4135143, 1099511627776⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨5972599, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨9991217, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2829, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨15093, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15093, 16384⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 04 certificate on `[669/500, 671/500]`. -/
def prawitzN15To19Strip04 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨669, 500⟩
    rhoHi := ⟨671, 500⟩
    betaHiLo := ⟨223581, 250000⟩
    cells := [prawitzN15To19S04C0] }

/-- Strip 05, cell 0 (`ρ ∈ [671/500, 1347/1000]`, `Hstar ∈ [892897/1000000, 1/1]`, 71 panels, max sharpened score ≤ 0.409686434 < 0.4097). -/
def prawitzN15To19S05C0 : PrawitzHCellSpec :=
  { hLo := ⟨892897, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨892897, 1000000⟩
    c := ⟨67, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨7, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨49, 1099511627776⟩)) },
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
      { tL := ⟨409, 4480⟩, tR := ⟨203, 2048⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨203, 2048⟩, tR := ⟨7479, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7479, 71680⟩, tR := ⟨7853, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7853, 71680⟩, tR := ⟨8227, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8227, 71680⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1927447, 1099511627776⟩)) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨1046405, 549755813888⟩)) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨156107, 68719476736⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨4339629, 1099511627776⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨5972599, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨9991217, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨963, 3584⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2177, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2177, 4096⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3199, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3199, 4096⟩, tR := ⟨1663, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1663, 2048⟩, tR := ⟨6779, 8192⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 05 certificate on `[671/500, 1347/1000]`. -/
def prawitzN15To19Strip05 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨671, 500⟩
    rhoHi := ⟨1347, 1000⟩
    betaHiLo := ⟨892897, 1000000⟩
    cells := [prawitzN15To19S05C0] }

/-- Strip 06, cell 0 (`ρ ∈ [1347/1000, 169/125]`, `Hstar ∈ [445737/500000, 1/1]`, 66 panels, max sharpened score ≤ 0.409685199 < 0.4097). -/
def prawitzN15To19S06C0 : PrawitzHCellSpec :=
  { hLo := ⟨445737, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨445737, 500000⟩
    c := ⟨67, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨51, 1099511627776⟩)) },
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
      { tL := ⟨409, 4480⟩, tR := ⟨3459, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3459, 35840⟩, tR := ⟨7479, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7479, 71680⟩, tR := ⟨7853, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7853, 71680⟩, tR := ⟨8227, 71680⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8227, 71680⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨2014471, 1099511627776⟩)) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨2195667, 1099511627776⟩)) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1312229, 549755813888⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨4549049, 1099511627776⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨6156683, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨9991217, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨1010667, 68719476736⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2629, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2629, 8192⟩, tR := ⟨7001, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7001, 20480⟩, tR := ⟨14859, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14859, 40960⟩, tR := ⟨3929, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3929, 10240⟩, tR := ⟨1743, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1743, 4096⟩, tR := ⟨2393, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2393, 5120⟩, tR := ⟨10429, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10429, 20480⟩, tR := ⟨5643, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5643, 10240⟩, tR := ⟨23429, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23429, 40960⟩, tR := ⟨12143, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12143, 20480⟩, tR := ⟨25143, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25143, 40960⟩, tR := ⟨325, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨325, 512⟩, tR := ⟨1359, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1359, 2048⟩, tR := ⟨709, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨709, 1024⟩, tR := ⟨1477, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1477, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1599, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1599, 2048⟩, tR := ⟨831, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨831, 1024⟩, tR := ⟨3387, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3387, 4096⟩, tR := ⟨1725, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1725, 2048⟩, tR := ⟨3513, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3513, 4096⟩, tR := ⟨447, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨447, 512⟩, tR := ⟨3639, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3639, 4096⟩, tR := ⟨1851, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1851, 2048⟩, tR := ⟨957, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨957, 1024⟩, tR := ⟨3891, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3891, 4096⟩, tR := ⟨1977, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1977, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 06 certificate on `[1347/1000, 169/125]`. -/
def prawitzN15To19Strip06 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨1347, 1000⟩
    rhoHi := ⟨169, 125⟩
    betaHiLo := ⟨445737, 500000⟩
    cells := [prawitzN15To19S06C0] }

/-- Strip 07, cell 0 (`ρ ∈ [169/125, 681/500]`, `Hstar ∈ [888637/1000000, 1/1]`, 112 panels, max sharpened score ≤ 0.409693222 < 0.4097). -/
def prawitzN15To19S07C0 : PrawitzHCellSpec :=
  { hLo := ⟨888637, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨888637, 1000000⟩
    c := ⟨67, 25⟩
    tau := ⟨7, 25⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨2871, 256000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨2871, 256000⟩, tR := ⟨1871, 128000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1871, 128000⟩, tR := ⟨4613, 256000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨4613, 256000⟩, tR := ⟨1371, 64000⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1371, 64000⟩, tR := ⟨1271, 51200⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨1271, 51200⟩, tR := ⟨3613, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3613, 128000⟩, tR := ⟨8097, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8097, 256000⟩, tR := ⟨1121, 32000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1121, 32000⟩, tR := ⟨9839, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨9839, 256000⟩, tR := ⟨1071, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1071, 25600⟩, tR := ⟨11581, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨11581, 256000⟩, tR := ⟨3113, 64000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3113, 64000⟩, tR := ⟨13323, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨13323, 256000⟩, tR := ⟨7097, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7097, 128000⟩, tR := ⟨3013, 51200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3013, 51200⟩, tR := ⟨249, 4000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨249, 4000⟩, tR := ⟨16807, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨16807, 256000⟩, tR := ⟨8839, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨8839, 128000⟩, tR := ⟨18549, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨18549, 256000⟩, tR := ⟨971, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨971, 12800⟩, tR := ⟨20291, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨20291, 256000⟩, tR := ⟨10581, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨10581, 128000⟩, tR := ⟨22033, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨22033, 256000⟩, tR := ⟨951, 10240⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨951, 10240⟩, tR := ⟨25517, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨25517, 256000⟩, tR := ⟨27259, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨27259, 256000⟩, tR := ⟨29001, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨29001, 256000⟩, tR := ⟨1867, 16000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1867, 16000⟩, tR := ⟨30743, 256000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨30743, 256000⟩, tR := ⟨15807, 128000⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨15807, 128000⟩, tR := ⟨6497, 51200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨6497, 51200⟩, tR := ⟨8339, 64000⟩, smooth := some ((.coord .right), .exact, (.const ⟨1213321, 549755813888⟩)) },
      { tL := ⟨8339, 64000⟩, tR := ⟨34227, 256000⟩, smooth := some ((.coord .right), .exact, (.const ⟨2720579, 1099511627776⟩)) },
      { tL := ⟨34227, 256000⟩, tR := ⟨17549, 128000⟩, smooth := some ((.coord .right), .exact, (.const ⟨1518159, 549755813888⟩)) },
      { tL := ⟨17549, 128000⟩, tR := ⟨35969, 256000⟩, smooth := some ((.coord .right), .exact, (.const ⟨3373949, 1099511627776⟩)) },
      { tL := ⟨35969, 256000⟩, tR := ⟨921, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨1866695, 549755813888⟩)) },
      { tL := ⟨921, 6400⟩, tR := ⟨37711, 256000⟩, smooth := some ((.coord .right), .exact, (.const ⟨4204317, 1099511627776⟩)) },
      { tL := ⟨37711, 256000⟩, tR := ⟨19291, 128000⟩, smooth := some ((.coord .right), .exact, (.const ⟨5030321, 1099511627776⟩)) },
      { tL := ⟨19291, 128000⟩, tR := ⟨39453, 256000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨39453, 256000⟩, tR := ⟨10081, 64000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨10081, 64000⟩, tR := ⟨8239, 51200⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8239, 51200⟩, tR := ⟨21033, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨21033, 128000⟩, tR := ⟨1369, 8000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1369, 8000⟩, tR := ⟨911, 5120⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨911, 5120⟩, tR := ⟨11823, 64000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨11823, 64000⟩, tR := ⟨24517, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨24517, 128000⟩, tR := ⟨6347, 32000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6347, 32000⟩, tR := ⟨26259, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨26259, 128000⟩, tR := ⟨2713, 12800⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2713, 12800⟩, tR := ⟨28001, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨28001, 128000⟩, tR := ⟨3609, 16000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3609, 16000⟩, tR := ⟨29743, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨29743, 128000⟩, tR := ⟨15307, 64000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨15307, 64000⟩, tR := ⟨6297, 25600⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6297, 25600⟩, tR := ⟨8089, 32000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨8089, 32000⟩, tR := ⟨33227, 128000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨33227, 128000⟩, tR := ⟨17049, 64000⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨17049, 64000⟩, tR := ⟨7, 25⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨7, 25⟩, tR := ⟨29801, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨29801, 102400⟩, tR := ⟨3093, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3093, 10240⟩, tR := ⟨32059, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨32059, 102400⟩, tR := ⟨8297, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8297, 25600⟩, tR := ⟨34317, 102400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨34317, 102400⟩, tR := ⟨17723, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨17723, 51200⟩, tR := ⟨1463, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1463, 4096⟩, tR := ⟨4713, 12800⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4713, 12800⟩, tR := ⟨19981, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨19981, 51200⟩, tR := ⟨2111, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2111, 5120⟩, tR := ⟨22239, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨22239, 51200⟩, tR := ⟨2921, 6400⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2921, 6400⟩, tR := ⟨24497, 51200⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨24497, 51200⟩, tR := ⟨12813, 25600⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨12813, 25600⟩, tR := ⟨5351, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5351, 10240⟩, tR := ⟨6971, 12800⟩, smooth := some (.line, .exact) },
      { tL := ⟨6971, 12800⟩, tR := ⟨29013, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨29013, 51200⟩, tR := ⟨11831, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11831, 20480⟩, tR := ⟨15071, 25600⟩, smooth := some (.line, .exact) },
      { tL := ⟨15071, 25600⟩, tR := ⟨61413, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨61413, 102400⟩, tR := ⟨31271, 51200⟩, smooth := some (.line, .exact) },
      { tL := ⟨31271, 51200⟩, tR := ⟨63671, 102400⟩, smooth := some (.line, .exact) },
      { tL := ⟨63671, 102400⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨693, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨693, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨723, 1024⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨753, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨753, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1567, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1567, 2048⟩, tR := ⟨799, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨799, 1024⟩, tR := ⟨1629, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1629, 2048⟩, tR := ⟨415, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨415, 512⟩, tR := ⟨1691, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1691, 2048⟩, tR := ⟨3413, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3413, 4096⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨861, 1024⟩, tR := ⟨1753, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1753, 2048⟩, tR := ⟨223, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨223, 256⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨923, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨923, 1024⟩, tR := ⟨3723, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3723, 4096⟩, tR := ⟨1877, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1877, 2048⟩, tR := ⟨3785, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3785, 4096⟩, tR := ⟨477, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨477, 512⟩, tR := ⟨1939, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1939, 2048⟩, tR := ⟨3909, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3909, 4096⟩, tR := ⟨985, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨985, 1024⟩, tR := ⟨127, 128⟩, smooth := some (.curve, .upper) },
      { tL := ⟨127, 128⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 07 certificate on `[169/125, 681/500]`. -/
def prawitzN15To19Strip07 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨169, 125⟩
    rhoHi := ⟨681, 500⟩
    betaHiLo := ⟨888637, 1000000⟩
    cells := [prawitzN15To19S07C0] }

/-- Strip 08, cell 0 (`ρ ∈ [681/500, 343/250]`, `Hstar ∈ [221453/250000, 1/1]`, 81 panels, max sharpened score ≤ 0.409694969 < 0.4097). -/
def prawitzN15To19S08C0 : PrawitzHCellSpec :=
  { hLo := ⟨221453, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨221453, 250000⟩
    c := ⟨66, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 512⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 512⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨13, 274877906944⟩)) },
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
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨1223195, 549755813888⟩)) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1471779, 549755813888⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨991, 7168⟩, smooth := some ((.coord .right), .exact, (.const ⟨109529, 34359738368⟩)) },
      { tL := ⟨991, 7168⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨2066305, 549755813888⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨301741, 68719476736⟩)) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨5590951, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨9182133, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨22603417, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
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
      { tL := ⟨3, 10⟩, tR := ⟨2631, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2631, 8192⟩, tR := ⟨7011, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7011, 20480⟩, tR := ⟨14889, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14889, 40960⟩, tR := ⟨3939, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3939, 10240⟩, tR := ⟨16623, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨16623, 40960⟩, tR := ⟨1749, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 4096⟩, tR := ⟨2403, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2403, 5120⟩, tR := ⟨10479, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10479, 20480⟩, tR := ⟨4365, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨4365, 8192⟩, tR := ⟨5673, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5673, 10240⟩, tR := ⟨23559, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23559, 40960⟩, tR := ⟨12213, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12213, 20480⟩, tR := ⟨25293, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25293, 40960⟩, tR := ⟨51453, 81920⟩, smooth := some (.line, .exact) },
      { tL := ⟨51453, 81920⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨2673, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2673, 4096⟩, tR := ⟨1365, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1365, 2048⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨12543, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨12543, 16384⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 08 certificate on `[681/500, 343/250]`. -/
def prawitzN15To19Strip08 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨681, 500⟩
    rhoHi := ⟨343, 250⟩
    betaHiLo := ⟨221453, 250000⟩
    cells := [prawitzN15To19S08C0] }

/-- Strip 09, cell 0 (`ρ ∈ [343/250, 691/500]`, `Hstar ∈ [883001/1000000, 1/1]`, 67 panels, max sharpened score ≤ 0.409680217 < 0.4097). -/
def prawitzN15To19S09C0 : PrawitzHCellSpec :=
  { hLo := ⟨883001, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨883001, 1000000⟩
    c := ⟨66, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨3, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨3, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨55, 1099511627776⟩)) },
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
      { tL := ⟨1823, 17920⟩, tR := ⟨3833, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3833, 35840⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1604543, 549755813888⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨5484037, 1099511627776⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨7549579, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨10067479, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨7187881, 549755813888⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨22603417, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2177, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2177, 4096⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13563, 16384⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨14073, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14073, 16384⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨14583, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨14583, 16384⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨15603, 16384⟩, smooth := some (.curve, .upper) },
      { tL := ⟨15603, 16384⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 09 certificate on `[343/250, 691/500]`. -/
def prawitzN15To19Strip09 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨343, 250⟩
    rhoHi := ⟨691, 500⟩
    betaHiLo := ⟨883001, 1000000⟩
    cells := [prawitzN15To19S09C0] }

/-- Strip 10, cell 0 (`ρ ∈ [691/500, 174/125]`, `Hstar ∈ [880203/1000000, 1/1]`, 59 panels, max sharpened score ≤ 0.409684878 < 0.4097). -/
def prawitzN15To19S10C0 : PrawitzHCellSpec :=
  { hLo := ⟨880203, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨880203, 1000000⟩
    c := ⟨66, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨29, 549755813888⟩)) },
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
      { tL := ⟨201, 1792⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2197, 17920⟩, tR := ⟨4581, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨4581, 35840⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨2968911, 549755813888⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨8207521, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨10993567, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨7187881, 549755813888⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨22603417, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨34623629, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨657, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨657, 2048⟩, tR := ⟨1749, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 5120⟩, tR := ⟨3711, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3711, 10240⟩, tR := ⟨981, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨981, 2560⟩, tR := ⟨435, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨435, 1024⟩, tR := ⟨597, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨597, 1280⟩, tR := ⟨2601, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2601, 5120⟩, tR := ⟨1083, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1083, 2048⟩, tR := ⟨1407, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1407, 2560⟩, tR := ⟨5841, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5841, 10240⟩, tR := ⟨3027, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3027, 5120⟩, tR := ⟨6267, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6267, 10240⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨663, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨663, 1024⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3197, 4096⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1661, 2048⟩, tR := ⟨3447, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3447, 4096⟩, tR := ⟨893, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨893, 1024⟩, tR := ⟨3697, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3697, 4096⟩, tR := ⟨1911, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1911, 2048⟩, tR := ⟨3947, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3947, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 10 certificate on `[691/500, 174/125]`. -/
def prawitzN15To19Strip10 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨691, 500⟩
    rhoHi := ⟨174, 125⟩
    betaHiLo := ⟨880203, 1000000⟩
    cells := [prawitzN15To19S10C0] }

/-- Strip 11, cell 0 (`ρ ∈ [174/125, 701/500]`, `Hstar ∈ [877417/1000000, 1/1]`, 53 panels, max sharpened score ≤ 0.409610681 < 0.4097). -/
def prawitzN15To19S11C0 : PrawitzHCellSpec :=
  { hLo := ⟨877417, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨877417, 1000000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨1, 137438953472⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨55, 1099511627776⟩)) },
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
      { tL := ⟨201, 1792⟩, tR := ⟨2197, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨2749783, 1099511627776⟩)) },
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨1030287, 274877906944⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨92703, 17179869184⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨8246973, 1099511627776⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨5556789, 549755813888⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨910457, 68719476736⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨20063617, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨30744205, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨329, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨329, 1024⟩, tR := ⟨877, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨877, 2560⟩, tR := ⟨1863, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1863, 5120⟩, tR := ⟨493, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨493, 1280⟩, tR := ⟨219, 512⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨219, 512⟩, tR := ⟨301, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨301, 640⟩, tR := ⟨1313, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 2560⟩, tR := ⟨711, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨711, 1280⟩, tR := ⟨2953, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2953, 5120⟩, tR := ⟨1531, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1531, 2560⟩, tR := ⟨3171, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3171, 5120⟩, tR := ⟨41, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨41, 64⟩, tR := ⟨89, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨89, 128⟩, tR := ⟨185, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨185, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 11 certificate on `[174/125, 701/500]`. -/
def prawitzN15To19Strip11 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨174, 125⟩
    rhoHi := ⟨701, 500⟩
    betaHiLo := ⟨877417, 1000000⟩
    cells := [prawitzN15To19S11C0] }

/-- Strip 12, cell 0 (`ρ ∈ [701/500, 353/250]`, `Hstar ∈ [218661/250000, 1/1]`, 49 panels, max sharpened score ≤ 0.409650574 < 0.4097). -/
def prawitzN15To19S12C0 : PrawitzHCellSpec :=
  { hLo := ⟨218661, 250000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨218661, 250000⟩
    c := ⟨13, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, (.const ⟨29, 549755813888⟩)) },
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
      { tL := ⟨2197, 17920⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, (.const ⟨4420017, 1099511627776⟩)) },
      { tL := ⟨149, 1120⟩, tR := ⟨2571, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨1595781, 274877906944⟩)) },
      { tL := ⟨2571, 17920⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, (.const ⟨4451333, 549755813888⟩)) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨12041173, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨7923009, 549755813888⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨20344639, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨30744205, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨46018325, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨138983387, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2631, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2631, 8192⟩, tR := ⟨7011, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7011, 20480⟩, tR := ⟨3939, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3939, 10240⟩, tR := ⟨1749, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1749, 4096⟩, tR := ⟨2403, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2403, 5120⟩, tR := ⟨10479, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10479, 20480⟩, tR := ⟨5673, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5673, 10240⟩, tR := ⟨23559, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23559, 40960⟩, tR := ⟨12213, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12213, 20480⟩, tR := ⟨25293, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25293, 40960⟩, tR := ⟨327, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨711, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨711, 1024⟩, tR := ⟨1479, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1479, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 12 certificate on `[701/500, 353/250]`. -/
def prawitzN15To19Strip12 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨701, 500⟩
    rhoHi := ⟨353, 250⟩
    betaHiLo := ⟨218661, 250000⟩
    cells := [prawitzN15To19S12C0] }

/-- Strip 13, cell 0 (`ρ ∈ [353/250, 179/125]`, `Hstar ∈ [173827/200000, 1/1]`, 91 panels, max sharpened score ≤ 0.409693237 < 0.4097). -/
def prawitzN15To19S13C0 : PrawitzHCellSpec :=
  { hLo := ⟨173827, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨173827, 200000⟩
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
      { tL := ⟨197, 1280⟩, tR := ⟨5703, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨10198557, 1099511627776⟩)) },
      { tL := ⟨5703, 35840⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨2951981, 274877906944⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨6077, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨13578507, 1099511627776⟩)) },
      { tL := ⟨6077, 35840⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨3878529, 274877906944⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨6451, 35840⟩, smooth := some ((.coord .right), .exact, (.const ⟨17617211, 1099511627776⟩)) },
      { tL := ⟨6451, 35840⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨19944511, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨30744205, 1099511627776⟩)) },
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
      { tL := ⟨6267, 10240⟩, tR := ⟨12747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12747, 20480⟩, tR := ⟨81, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨81, 128⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨177, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨177, 256⟩, tR := ⟨369, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨369, 512⟩, tR := ⟨753, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨753, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6269, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6269, 8192⟩, tR := ⟨3197, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3197, 4096⟩, tR := ⟨6519, 8192⟩, smooth := some (.curve, .exact) },
      { tL := ⟨6519, 8192⟩, tR := ⟨1661, 2048⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 13 certificate on `[353/250, 179/125]`. -/
def prawitzN15To19Strip13 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨353, 250⟩
    rhoHi := ⟨179, 125⟩
    betaHiLo := ⟨173827, 200000⟩
    cells := [prawitzN15To19S13C0] }

/-- Strip 14, cell 0 (`ρ ∈ [179/125, 363/250]`, `Hstar ∈ [863677/1000000, 1/1]`, 60 panels, max sharpened score ≤ 0.409675328 < 0.4097). -/
def prawitzN15To19S14C0 : PrawitzHCellSpec :=
  { hLo := ⟨863677, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨863677, 1000000⟩
    c := ⟨64, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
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
      { tL := ⟨2571, 17920⟩, tR := ⟨5329, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨5329, 35840⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨7456737, 549755813888⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨9958589, 549755813888⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨25979437, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨16586911, 549755813888⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨649225, 17179869184⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨29904747, 549755813888⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨10751099, 137438953472⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .left) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨8299, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8299, 20480⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2177, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2177, 4096⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨7929, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7929, 8192⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 14 certificate on `[179/125, 363/250]`. -/
def prawitzN15To19Strip14 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨179, 125⟩
    rhoHi := ⟨363, 250⟩
    betaHiLo := ⟨863677, 1000000⟩
    cells := [prawitzN15To19S14C0] }

/-- Strip 15, cell 0 (`ρ ∈ [363/250, 184/125]`, `Hstar ∈ [858269/1000000, 1/1]`, 51 panels, max sharpened score ≤ 0.409630715 < 0.4097). -/
def prawitzN15To19S15C0 : PrawitzHCellSpec :=
  { hLo := ⟨858269, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨858269, 1000000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨9, 1099511627776⟩)) },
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
      { tL := ⟨197, 1280⟩, tR := ⟨589, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨15677953, 1099511627776⟩)) },
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨21076667, 1099511627776⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨27684639, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨35614103, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨44958661, 1099511627776⟩)) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨55788797, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨6938867, 68719476736⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨208462699, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨188384753, 549755813888⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2633, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2633, 8192⟩, tR := ⟨7021, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7021, 20480⟩, tR := ⟨14919, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14919, 40960⟩, tR := ⟨3949, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3949, 10240⟩, tR := ⟨1755, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1755, 4096⟩, tR := ⟨2413, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2413, 5120⟩, tR := ⟨10529, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10529, 20480⟩, tR := ⟨4387, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4387, 8192⟩, tR := ⟨5703, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5703, 10240⟩, tR := ⟨23689, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23689, 40960⟩, tR := ⟨12283, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12283, 20480⟩, tR := ⟨25443, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25443, 40960⟩, tR := ⟨329, 512⟩, smooth := some (.line, .exact) },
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

/-- Closed `ρ`-strip 15 certificate on `[363/250, 184/125]`. -/
def prawitzN15To19Strip15 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨363, 250⟩
    rhoHi := ⟨184, 125⟩
    betaHiLo := ⟨858269, 1000000⟩
    cells := [prawitzN15To19S15C0] }

/-- Strip 16, cell 0 (`ρ ∈ [184/125, 373/250]`, `Hstar ∈ [85291/100000, 1/1]`, 47 panels, max sharpened score ≤ 0.409610701 < 0.4097). -/
def prawitzN15To19S16C0 : PrawitzHCellSpec :=
  { hLo := ⟨85291, 100000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨85291, 100000⟩
    c := ⟨63, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨515, 549755813888⟩)) },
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
      { tL := ⟨589, 3584⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨23907815, 1099511627776⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨31550637, 1099511627776⟩)) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨40789263, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨83741757, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨15918797, 137438953472⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨208462699, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨188384753, 549755813888⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .left) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2829, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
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

/-- Closed `ρ`-strip 16 certificate on `[184/125, 373/250]`. -/
def prawitzN15To19Strip16 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨184, 125⟩
    rhoHi := ⟨373, 250⟩
    betaHiLo := ⟨85291, 100000⟩
    cells := [prawitzN15To19S16C0] }

/-- Strip 17, cell 0 (`ρ ∈ [373/250, 189/125]`, `Hstar ∈ [2119/2500, 1/1]`, 44 panels, max sharpened score ≤ 0.409633078 < 0.4097). -/
def prawitzN15To19S17C0 : PrawitzHCellSpec :=
  { hLo := ⟨2119, 2500⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨2119, 2500⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨467, 35840⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨1015, 1099511627776⟩)) },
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
      { tL := ⟨197, 1280⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨7594871, 274877906944⟩)) },
      { tL := ⟨783, 4480⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨53319579, 1099511627776⟩)) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, (.const ⟨86978389, 1099511627776⟩)) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨133618123, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨6101179, 34359738368⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨333502007, 1099511627776⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨575512311, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2633, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2633, 8192⟩, tR := ⟨7021, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7021, 20480⟩, tR := ⟨3949, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3949, 10240⟩, tR := ⟨1755, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1755, 4096⟩, tR := ⟨2413, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2413, 5120⟩, tR := ⟨10529, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10529, 20480⟩, tR := ⟨5703, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5703, 10240⟩, tR := ⟨23689, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23689, 40960⟩, tR := ⟨12283, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12283, 20480⟩, tR := ⟨25443, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨25443, 40960⟩, tR := ⟨329, 512⟩, smooth := some (.line, .exact) },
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

/-- Closed `ρ`-strip 17 certificate on `[373/250, 189/125]`. -/
def prawitzN15To19Strip17 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨373, 250⟩
    rhoHi := ⟨189, 125⟩
    betaHiLo := ⟨2119, 2500⟩
    cells := [prawitzN15To19S17C0] }

/-- Strip 18, cell 0 (`ρ ∈ [189/125, 383/250]`, `Hstar ∈ [842339/1000000, 1/1]`, 42 panels, max sharpened score ≤ 0.409628167 < 0.4097). -/
def prawitzN15To19S18C0 : PrawitzHCellSpec :=
  { hLo := ⟨842339, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨842339, 1000000⟩
    c := ⟨62, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, (.const ⟨129, 1099511627776⟩)) },
      { tL := ⟨307, 15360⟩, tR := ⟨247, 7680⟩, smooth := some (.line, .exact, (.const ⟨2177, 1099511627776⟩)) },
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
      { tL := ⟨1369, 7680⟩, tR := ⟨195, 1024⟩, smooth := some ((.coord .right), .exact, (.const ⟨5486431, 137438953472⟩)) },
      { tL := ⟨195, 1024⟩, tR := ⟨389, 1920⟩, smooth := some ((.coord .right), .exact, (.const ⟨29613527, 549755813888⟩)) },
      { tL := ⟨389, 1920⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨130107875, 1099511627776⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨193, 768⟩, smooth := some ((.coord .right), .exact, (.const ⟨210236017, 1099511627776⟩)) },
      { tL := ⟨193, 768⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, (.const ⟨79982091, 274877906944⟩)) },
      { tL := ⟨2117, 7680⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨289418635, 549755813888⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨681, 1024⟩, smooth := some (.line, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3327, 4096⟩, tR := ⟨6909, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6909, 8192⟩, tR := ⟨1791, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1791, 2048⟩, tR := ⟨7419, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨7419, 8192⟩, tR := ⟨3837, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3837, 4096⟩, tR := ⟨1023, 1024⟩, smooth := some (.curve, .upper) }
    ] }

/-- Closed `ρ`-strip 18 certificate on `[189/125, 383/250]`. -/
def prawitzN15To19Strip18 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨189, 125⟩
    rhoHi := ⟨383, 250⟩
    betaHiLo := ⟨842339, 1000000⟩
    cells := [prawitzN15To19S18C0] }

/-- Strip 19, cell 0 (`ρ ∈ [383/250, 393/250]`, `Hstar ∈ [20799/25000, 1/1]`, 74 panels, max sharpened score ≤ 0.409694405 < 0.4097). -/
def prawitzN15To19S19C0 : PrawitzHCellSpec :=
  { hLo := ⟨20799, 25000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨20799, 25000⟩
    c := ⟨61, 25⟩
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
      { tL := ⟨3693, 17920⟩, tR := ⟨7573, 35840⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨7573, 35840⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, (.const ⟨113169605, 1099511627776⟩)) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨139882857, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨4441, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨85409715, 549755813888⟩)) },
      { tL := ⟨4441, 17920⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨103147605, 549755813888⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨963, 3584⟩, smooth := some ((.coord .right), .exact, (.const ⟨30826453, 137438953472⟩)) },
      { tL := ⟨963, 3584⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨146027287, 549755813888⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨5189, 17920⟩, smooth := some ((.coord .right), .exact, (.const ⟨382881375, 1099511627776⟩)) },
      { tL := ⟨5189, 17920⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨500118031, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1315, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1315, 4096⟩, tR := ⟨3503, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3503, 10240⟩, tR := ⟨7437, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨7437, 20480⟩, tR := ⟨1967, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1967, 5120⟩, tR := ⟨8299, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨8299, 20480⟩, tR := ⟨873, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨873, 2048⟩, tR := ⟨9161, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨9161, 20480⟩, tR := ⟨1199, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1199, 2560⟩, tR := ⟨10023, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10023, 20480⟩, tR := ⟨5227, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5227, 10240⟩, tR := ⟨2177, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2177, 4096⟩, tR := ⟨2829, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2829, 5120⟩, tR := ⟨11747, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11747, 20480⟩, tR := ⟨6089, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6089, 10240⟩, tR := ⟨12609, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12609, 20480⟩, tR := ⟨163, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨163, 256⟩, tR := ⟨1333, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1333, 2048⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨355, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨355, 512⟩, tR := ⟨739, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨739, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨6399, 8192⟩, smooth := some (.curve, .upper) },
      { tL := ⟨6399, 8192⟩, tR := ⟨13053, 16384⟩, smooth := some (.curve, .exact) },
      { tL := ⟨13053, 16384⟩, tR := ⟨3327, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3327, 4096⟩, tR := ⟨13563, 16384⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 19 certificate on `[383/250, 393/250]`. -/
def prawitzN15To19Strip19 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨383, 250⟩
    rhoHi := ⟨393, 250⟩
    betaHiLo := ⟨20799, 25000⟩
    cells := [prawitzN15To19S19C0] }

/-- Strip 20, cell 0 (`ρ ∈ [393/250, 403/250]`, `Hstar ∈ [82177/100000, 1/1]`, 55 panels, max sharpened score ≤ 0.409629613 < 0.4097). -/
def prawitzN15To19S20C0 : PrawitzHCellSpec :=
  { hLo := ⟨82177, 100000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨82177, 100000⟩
    c := ⟨61, 25⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨3, 274877906944⟩)) },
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
      { tL := ⟨783, 4480⟩, tR := ⟨3319, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3319, 17920⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨3693, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3693, 17920⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨173862651, 1099511627776⟩)) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, (.const ⟨316821297, 1099511627776⟩)) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, (.const ⟨459149263, 1099511627776⟩)) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨80403049, 137438953472⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2625, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2625, 8192⟩, tR := ⟨6981, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6981, 20480⟩, tR := ⟨14799, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14799, 40960⟩, tR := ⟨3909, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3909, 10240⟩, tR := ⟨1731, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1731, 4096⟩, tR := ⟨2373, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2373, 5120⟩, tR := ⟨10329, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10329, 20480⟩, tR := ⟨4299, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4299, 8192⟩, tR := ⟨5583, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5583, 10240⟩, tR := ⟨23169, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23169, 40960⟩, tR := ⟨12003, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12003, 20480⟩, tR := ⟨24843, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24843, 40960⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨2631, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2631, 4096⟩, tR := ⟨705, 1024⟩, smooth := some (.curve, .exact) },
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

/-- Closed `ρ`-strip 20 certificate on `[393/250, 403/250]`. -/
def prawitzN15To19Strip20 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨393, 250⟩
    rhoHi := ⟨403, 250⟩
    betaHiLo := ⟨82177, 100000⟩
    cells := [prawitzN15To19S20C0] }

/-- Strip 21, cell 0 (`ρ ∈ [403/250, 413/250]`, `Hstar ∈ [162353/200000, 1/1]`, 47 panels, max sharpened score ≤ 0.409586345 < 0.4097). -/
def prawitzN15To19S21C0 : PrawitzHCellSpec :=
  { hLo := ⟨162353, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨162353, 200000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨427, 30720⟩, smooth := some (.line, .exact, (.const ⟨19, 1099511627776⟩)) },
      { tL := ⟨427, 30720⟩, tR := ⟨307, 15360⟩, smooth := some (.line, .exact, (.const ⟨39, 274877906944⟩)) },
      { tL := ⟨307, 15360⟩, tR := ⟨247, 7680⟩, smooth := some (.line, .exact, (.const ⟨1349, 549755813888⟩)) },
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
      { tL := ⟨193, 768⟩, tR := ⟨2117, 7680⟩, smooth := some ((.coord .right), .exact, (.const ⟨127191669, 274877906944⟩)) },
      { tL := ⟨2117, 7680⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨191890367, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨1313, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1313, 4096⟩, tR := ⟨3493, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3493, 10240⟩, tR := ⟨1957, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1957, 5120⟩, tR := ⟨867, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨867, 2048⟩, tR := ⟨1189, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1189, 2560⟩, tR := ⟨5177, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨5177, 10240⟩, tR := ⟨2155, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2155, 4096⟩, tR := ⟨2799, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2799, 5120⟩, tR := ⟨11617, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11617, 20480⟩, tR := ⟨6019, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨6019, 10240⟩, tR := ⟨12459, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨12459, 20480⟩, tR := ⟨161, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨161, 256⟩, tR := ⟨353, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨353, 512⟩, tR := ⟨737, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨737, 1024⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3193, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3193, 4096⟩, tR := ⟨1657, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1657, 2048⟩, tR := ⟨3435, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3435, 4096⟩, tR := ⟨889, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨889, 1024⟩, tR := ⟨3677, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3677, 4096⟩, tR := ⟨1899, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1899, 2048⟩, tR := ⟨505, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨505, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 21 certificate on `[403/250, 413/250]`. -/
def prawitzN15To19Strip21 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨403, 250⟩
    rhoHi := ⟨413, 250⟩
    betaHiLo := ⟨162353, 200000⟩
    cells := [prawitzN15To19S21C0] }

/-- Strip 22, cell 0 (`ρ ∈ [413/250, 423/250]`, `Hstar ∈ [400971/500000, 1/1]`, 44 panels, max sharpened score ≤ 0.409662934 < 0.4097). -/
def prawitzN15To19S22C0 : PrawitzHCellSpec :=
  { hLo := ⟨400971, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨400971, 500000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, (.const ⟨17, 549755813888⟩)) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨175, 549755813888⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨2531, 12800⟩, tR := ⟨1359, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1359, 6400⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨773, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨773, 3200⟩, tR := ⟨3279, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3279, 12800⟩, tR := ⟨1733, 6400⟩, smooth := some ((.coord .right), .exact, (.const ⟨478690631, 1099511627776⟩)) },
      { tL := ⟨1733, 6400⟩, tR := ⟨3653, 12800⟩, smooth := some ((.coord .right), .exact, (.const ⟨309737145, 549755813888⟩)) },
      { tL := ⟨3653, 12800⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨789381019, 1099511627776⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2621, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2621, 8192⟩, tR := ⟨6961, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6961, 20480⟩, tR := ⟨3889, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3889, 10240⟩, tR := ⟨1719, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1719, 4096⟩, tR := ⟨2353, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2353, 5120⟩, tR := ⟨10229, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨10229, 20480⟩, tR := ⟨5523, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5523, 10240⟩, tR := ⟨22909, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨22909, 40960⟩, tR := ⟨11863, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11863, 20480⟩, tR := ⟨24543, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨24543, 40960⟩, tR := ⟨317, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨317, 512⟩, tR := ⟨701, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨701, 1024⟩, tR := ⟨1469, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1469, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨825, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨825, 1024⟩, tR := ⟨1707, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1707, 2048⟩, tR := ⟨441, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨441, 512⟩, tR := ⟨1821, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1821, 2048⟩, tR := ⟨939, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨939, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 22 certificate on `[413/250, 423/250]`. -/
def prawitzN15To19Strip22 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨413, 250⟩
    rhoHi := ⟨423, 250⟩
    betaHiLo := ⟨400971, 500000⟩
    cells := [prawitzN15To19S22C0] }

/-- Strip 23, cell 0 (`ρ ∈ [423/250, 433/250]`, `Hstar ∈ [792299/1000000, 1/1]`, 44 panels, max sharpened score ≤ 0.409663323 < 0.4097). -/
def prawitzN15To19S23C0 : PrawitzHCellSpec :=
  { hLo := ⟨792299, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨792299, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, (.const ⟨19, 549755813888⟩)) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨49, 137438953472⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨2531, 12800⟩, tR := ⟨1359, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1359, 6400⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨773, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨773, 3200⟩, tR := ⟨3279, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3279, 12800⟩, tR := ⟨1733, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1733, 6400⟩, tR := ⟨3653, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3653, 12800⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, (.const ⟨235701067, 274877906944⟩)) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨327, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨327, 1024⟩, tR := ⟨867, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨867, 2560⟩, tR := ⟨483, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨483, 1280⟩, tR := ⟨213, 512⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨213, 512⟩, tR := ⟨291, 640⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨291, 640⟩, tR := ⟨1263, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1263, 2560⟩, tR := ⟨681, 1280⟩, smooth := some (.line, .exact) },
      { tL := ⟨681, 1280⟩, tR := ⟨1461, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1461, 2560⟩, tR := ⟨3021, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨3021, 5120⟩, tR := ⟨39, 64⟩, smooth := some (.line, .exact) },
      { tL := ⟨39, 64⟩, tR := ⟨321, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨321, 512⟩, tR := ⟨87, 128⟩, smooth := some (.curve, .exact) },
      { tL := ⟨87, 128⟩, tR := ⟨183, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨183, 256⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1643, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1643, 2048⟩, tR := ⟨3393, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3393, 4096⟩, tR := ⟨875, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨875, 1024⟩, tR := ⟨3607, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3607, 4096⟩, tR := ⟨1857, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1857, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 23 certificate on `[423/250, 433/250]`. -/
def prawitzN15To19Strip23 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨423, 250⟩
    rhoHi := ⟨433, 250⟩
    betaHiLo := ⟨792299, 1000000⟩
    cells := [prawitzN15To19S23C0] }

/-- Strip 24, cell 0 (`ρ ∈ [433/250, 443/250]`, `Hstar ∈ [78283/100000, 1/1]`, 45 panels, max sharpened score ≤ 0.409625777 < 0.4097). -/
def prawitzN15To19S24C0 : PrawitzHCellSpec :=
  { hLo := ⟨78283, 100000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨78283, 100000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, (.const ⟨21, 549755813888⟩)) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨109, 274877906944⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨2531, 12800⟩, tR := ⟨1359, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1359, 6400⟩, tR := ⟨581, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨581, 2560⟩, tR := ⟨773, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨773, 3200⟩, tR := ⟨3279, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3279, 12800⟩, tR := ⟨1733, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1733, 6400⟩, tR := ⟨3653, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3653, 12800⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨653, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨653, 2048⟩, tR := ⟨1729, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1729, 5120⟩, tR := ⟨961, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨961, 2560⟩, tR := ⟨423, 1024⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨423, 1024⟩, tR := ⟨577, 1280⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨577, 1280⟩, tR := ⟨2501, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2501, 5120⟩, tR := ⟨1347, 2560⟩, smooth := some (.line, .exact) },
      { tL := ⟨1347, 2560⟩, tR := ⟨5581, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5581, 10240⟩, tR := ⟨2887, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2887, 5120⟩, tR := ⟨5967, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5967, 10240⟩, tR := ⟨77, 128⟩, smooth := some (.line, .exact) },
      { tL := ⟨77, 128⟩, tR := ⟨327, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨327, 512⟩, tR := ⟨173, 256⟩, smooth := some (.curve, .exact) },
      { tL := ⟨173, 256⟩, tR := ⟨365, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨365, 512⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨793, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨793, 1024⟩, tR := ⟨409, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨409, 512⟩, tR := ⟨843, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨843, 1024⟩, tR := ⟨217, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨217, 256⟩, tR := ⟨459, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨459, 512⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 24 certificate on `[433/250, 443/250]`. -/
def prawitzN15To19Strip24 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨433, 250⟩
    rhoHi := ⟨443, 250⟩
    betaHiLo := ⟨78283, 100000⟩
    cells := [prawitzN15To19S24C0] }

/-- Strip 25, cell 0 (`ρ ∈ [443/250, 453/250]`, `Hstar ∈ [386767/500000, 1/1]`, 51 panels, max sharpened score ≤ 0.409609062 < 0.4097). -/
def prawitzN15To19S25C0 : PrawitzHCellSpec :=
  { hLo := ⟨386767, 500000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨386767, 500000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨467, 35840⟩, smooth := some (.line, .exact, (.const ⟨19, 1099511627776⟩)) },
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
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨2607, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2607, 8192⟩, tR := ⟨6891, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6891, 20480⟩, tR := ⟨14529, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14529, 40960⟩, tR := ⟨3819, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3819, 10240⟩, tR := ⟨1677, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1677, 4096⟩, tR := ⟨2283, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2283, 5120⟩, tR := ⟨9879, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨9879, 20480⟩, tR := ⟨4101, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4101, 8192⟩, tR := ⟨5313, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5313, 10240⟩, tR := ⟨21999, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨21999, 40960⟩, tR := ⟨11373, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11373, 20480⟩, tR := ⟨23493, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23493, 40960⟩, tR := ⟨303, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨303, 512⟩, tR := ⟨2505, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2505, 4096⟩, tR := ⟨1293, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1293, 2048⟩, tR := ⟨687, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨687, 1024⟩, tR := ⟨1455, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1455, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨3165, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3165, 4096⟩, tR := ⟨1629, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1629, 2048⟩, tR := ⟨3351, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3351, 4096⟩, tR := ⟨861, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨861, 1024⟩, tR := ⟨3537, 4096⟩, smooth := some (.curve, .upper) },
      { tL := ⟨3537, 4096⟩, tR := ⟨1815, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1815, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 25 certificate on `[443/250, 453/250]`. -/
def prawitzN15To19Strip25 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨443, 250⟩
    rhoHi := ⟨453, 250⟩
    betaHiLo := ⟨386767, 500000⟩
    cells := [prawitzN15To19S25C0] }

/-- Strip 26, cell 0 (`ρ ∈ [453/250, 463/250]`, `Hstar ∈ [764407/1000000, 1/1]`, 61 panels, max sharpened score ≤ 0.409643045 < 0.4097). -/
def prawitzN15To19S26C0 : PrawitzHCellSpec :=
  { hLo := ⟨764407, 1000000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨764407, 1000000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨587, 51200⟩, smooth := some (.line, .exact, (.const ⟨5, 549755813888⟩)) },
      { tL := ⟨587, 51200⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨133, 274877906944⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨661, 12800⟩, tR := ⟨1509, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1509, 25600⟩, tR := ⟨53, 800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨53, 800⟩, tR := ⟨1883, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1883, 25600⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨2257, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2257, 25600⟩, tR := ⟨611, 6400⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨611, 6400⟩, tR := ⟨2631, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2631, 25600⟩, tR := ⟨1409, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1409, 12800⟩, tR := ⟨601, 5120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨601, 5120⟩, tR := ⟨399, 3200⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨399, 3200⟩, tR := ⟨3379, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3379, 25600⟩, tR := ⟨1783, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1783, 12800⟩, tR := ⟨3753, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨3753, 25600⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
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
      { tL := ⟨3, 10⟩, tR := ⟨2603, 8192⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2603, 8192⟩, tR := ⟨6871, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6871, 20480⟩, tR := ⟨14469, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨14469, 40960⟩, tR := ⟨3799, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3799, 10240⟩, tR := ⟨15923, 40960⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨15923, 40960⟩, tR := ⟨1665, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1665, 4096⟩, tR := ⟨2263, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2263, 5120⟩, tR := ⟨18831, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨18831, 40960⟩, tR := ⟨9779, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨9779, 20480⟩, tR := ⟨4057, 8192⟩, smooth := some (.line, .exact) },
      { tL := ⟨4057, 8192⟩, tR := ⟨5253, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5253, 10240⟩, tR := ⟨21739, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨21739, 40960⟩, tR := ⟨11233, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11233, 20480⟩, tR := ⟨23193, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23193, 40960⟩, tR := ⟨299, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨299, 512⟩, tR := ⟨2477, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2477, 4096⟩, tR := ⟨1281, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1281, 2048⟩, tR := ⟨683, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨683, 1024⟩, tR := ⟨2817, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2817, 4096⟩, tR := ⟨1451, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1451, 2048⟩, tR := ⟨2987, 4096⟩, smooth := some (.curve, .exact) },
      { tL := ⟨2987, 4096⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1579, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1579, 2048⟩, tR := ⟨811, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨811, 1024⟩, tR := ⟨1665, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1665, 2048⟩, tR := ⟨427, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨427, 512⟩, tR := ⟨1751, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1751, 2048⟩, tR := ⟨897, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨897, 1024⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 26 certificate on `[453/250, 463/250]`. -/
def prawitzN15To19Strip26 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨453, 250⟩
    rhoHi := ⟨463, 250⟩
    betaHiLo := ⟨764407, 1000000⟩
    cells := [prawitzN15To19S26C0] }

/-- Strip 27, cell 0 (`ρ ∈ [463/250, 234/125]`, `Hstar ∈ [151981/200000, 1/1]`, 37 panels, max sharpened score ≤ 0.409502259 < 0.4097). -/
def prawitzN15To19S27C0 : PrawitzHCellSpec :=
  { hLo := ⟨151981, 200000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨151981, 200000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨1, 128⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨1, 128⟩, tR := ⟨327, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨327, 17920⟩, tR := ⟨257, 8960⟩, smooth := some (.line, .exact, (.const ⟨305, 137438953472⟩)) },
      { tL := ⟨257, 8960⟩, tR := ⟨701, 17920⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨701, 17920⟩, tR := ⟨111, 2240⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨111, 2240⟩, tR := ⟨215, 3584⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨215, 3584⟩, tR := ⟨631, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨631, 8960⟩, tR := ⟨207, 2560⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨207, 2560⟩, tR := ⟨409, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨409, 4480⟩, tR := ⟨1823, 17920⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1823, 17920⟩, tR := ⟨201, 1792⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨201, 1792⟩, tR := ⟨149, 1120⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨149, 1120⟩, tR := ⟨197, 1280⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨197, 1280⟩, tR := ⟨783, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨783, 4480⟩, tR := ⟨1753, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1753, 8960⟩, tR := ⟨97, 448⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨97, 448⟩, tR := ⟨2127, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2127, 8960⟩, tR := ⟨1157, 4480⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1157, 4480⟩, tR := ⟨2501, 8960⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨2501, 8960⟩, tR := ⟨3, 10⟩, smooth := some ((.coord .right), .exact, .right) }
    ]
    highPanels := [
      { tL := ⟨3, 10⟩, tR := ⟨6861, 20480⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨6861, 20480⟩, tR := ⟨3789, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3789, 10240⟩, tR := ⟨1659, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1659, 4096⟩, tR := ⟨2253, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨2253, 5120⟩, tR := ⟨9729, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨9729, 20480⟩, tR := ⟨5223, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5223, 10240⟩, tR := ⟨11163, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11163, 20480⟩, tR := ⟨23043, 40960⟩, smooth := some (.line, .exact) },
      { tL := ⟨23043, 40960⟩, tR := ⟨297, 512⟩, smooth := some (.line, .exact) },
      { tL := ⟨297, 512⟩, tR := ⟨2463, 4096⟩, smooth := some (.line, .exact) },
      { tL := ⟨2463, 4096⟩, tR := ⟨681, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨681, 1024⟩, tR := ⟨1449, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1449, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1619, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1619, 2048⟩, tR := ⟨851, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨851, 1024⟩, tR := ⟨1785, 2048⟩, smooth := some (.curve, .upper) },
      { tL := ⟨1785, 2048⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 27 certificate on `[463/250, 234/125]`. -/
def prawitzN15To19Strip27 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨463, 250⟩
    rhoHi := ⟨234, 125⟩
    betaHiLo := ⟨151981, 200000⟩
    cells := [prawitzN15To19S27C0] }

/-- Strip 28, cell 0 (`ρ ∈ [234/125, 19/10]`, `Hstar ∈ [94209/125000, 1/1]`, 49 panels, max sharpened score ≤ 0.409657528 < 0.4097). -/
def prawitzN15To19S28C0 : PrawitzHCellSpec :=
  { hLo := ⟨94209, 125000⟩
    hHi := ⟨1, 1⟩
    zetaLo := ⟨94209, 125000⟩
    c := ⟨12, 5⟩
    tau := ⟨3, 10⟩
    lowPanels := [
      { tL := ⟨1, 1024⟩, tR := ⟨5, 1024⟩, smooth := some (.line, .exact, (.const ⟨1, 274877906944⟩)) },
      { tL := ⟨5, 1024⟩, tR := ⟨587, 51200⟩, smooth := some (.line, .exact, (.const ⟨11, 1099511627776⟩)) },
      { tL := ⟨587, 51200⟩, tR := ⟨387, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨387, 25600⟩, tR := ⟨287, 12800⟩, smooth := some (.line, .exact, (.const ⟨297, 549755813888⟩)) },
      { tL := ⟨287, 12800⟩, tR := ⟨761, 25600⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨761, 25600⟩, tR := ⟨237, 6400⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨237, 6400⟩, tR := ⟨227, 5120⟩, smooth := some (.line, .exact, .right) },
      { tL := ⟨227, 5120⟩, tR := ⟨661, 12800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨661, 12800⟩, tR := ⟨1509, 25600⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨1509, 25600⟩, tR := ⟨53, 800⟩, smooth := some ((.coord .right), .exact, .right) },
      { tL := ⟨53, 800⟩, tR := ⟨207, 2560⟩, smooth := some (.line, .exact, .right) },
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
      { tL := ⟨3, 10⟩, tR := ⟨1299, 4096⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1299, 4096⟩, tR := ⟨3423, 10240⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨3423, 10240⟩, tR := ⟨1887, 5120⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1887, 5120⟩, tR := ⟨825, 2048⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨825, 2048⟩, tR := ⟨1119, 2560⟩, smooth := some ((.coord .right), .exact) },
      { tL := ⟨1119, 2560⟩, tR := ⟨4827, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨4827, 10240⟩, tR := ⟨2589, 5120⟩, smooth := some (.line, .exact) },
      { tL := ⟨2589, 5120⟩, tR := ⟨10707, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨10707, 20480⟩, tR := ⟨5529, 10240⟩, smooth := some (.line, .exact) },
      { tL := ⟨5529, 10240⟩, tR := ⟨11409, 20480⟩, smooth := some (.line, .exact) },
      { tL := ⟨11409, 20480⟩, tR := ⟨147, 256⟩, smooth := some (.line, .exact) },
      { tL := ⟨147, 256⟩, tR := ⟨1221, 2048⟩, smooth := some (.line, .exact) },
      { tL := ⟨1221, 2048⟩, tR := ⟨633, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨633, 1024⟩, tR := ⟨339, 512⟩, smooth := some (.curve, .exact) },
      { tL := ⟨339, 512⟩, tR := ⟨723, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨723, 1024⟩, tR := ⟨1491, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1491, 2048⟩, tR := ⟨3, 4⟩, smooth := some (.curve, .exact) },
      { tL := ⟨3, 4⟩, tR := ⟨1575, 2048⟩, smooth := some (.curve, .exact) },
      { tL := ⟨1575, 2048⟩, tR := ⟨807, 1024⟩, smooth := some (.curve, .exact) },
      { tL := ⟨807, 1024⟩, tR := ⟨423, 512⟩, smooth := some (.curve, .upper) },
      { tL := ⟨423, 512⟩, tR := ⟨885, 1024⟩, smooth := some (.curve, .upper) },
      { tL := ⟨885, 1024⟩, tR := ⟨231, 256⟩, smooth := some (.curve, .upper) },
      { tL := ⟨231, 256⟩, tR := ⟨1023, 1024⟩, smooth := some (.one, .upper) }
    ] }

/-- Closed `ρ`-strip 28 certificate on `[234/125, 19/10]`. -/
def prawitzN15To19Strip28 : PrawitzRhoStripSpec :=
  { rhoLo := ⟨234, 125⟩
    rhoHi := ⟨19, 10⟩
    betaHiLo := ⟨94209, 125000⟩
    cells := [prawitzN15To19S28C0] }

/-- Full 29-strip / 29-cell cover certificate for `ns = [15, 16, 17, 18, 19]` on `ρ ∈ [33/25, 19/10]`. -/
def prawitzN15To19Cover : PrawitzCoverSpec :=
  { ns := [15, 16, 17, 18, 19]
    rhoStart := ⟨33, 25⟩
    rhoEnd := ⟨19, 10⟩
    eps := prawitzDefaultEps
    target := prawitzFourierTarget
    strips := [prawitzN15To19Strip00, prawitzN15To19Strip01, prawitzN15To19Strip02, prawitzN15To19Strip03, prawitzN15To19Strip04, prawitzN15To19Strip05, prawitzN15To19Strip06, prawitzN15To19Strip07, prawitzN15To19Strip08, prawitzN15To19Strip09, prawitzN15To19Strip10, prawitzN15To19Strip11, prawitzN15To19Strip12, prawitzN15To19Strip13, prawitzN15To19Strip14, prawitzN15To19Strip15, prawitzN15To19Strip16, prawitzN15To19Strip17, prawitzN15To19Strip18, prawitzN15To19Strip19, prawitzN15To19Strip20, prawitzN15To19Strip21, prawitzN15To19Strip22, prawitzN15To19Strip23, prawitzN15To19Strip24, prawitzN15To19Strip25, prawitzN15To19Strip26, prawitzN15To19Strip27, prawitzN15To19Strip28] }

end BerryEsseen
