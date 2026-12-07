module

public import BerryEsseen.Analysis.FiniteFloorReserve
public import BerryEsseen.Certificates.FiniteFloorMidPoints

/-! # A binomial floor reserve on the central rows at indices 329–360 -/

public section
namespace BerryEsseen.BinaryGrid
open Set FiniteFloor

theorem finite_floor_reserve_329_through_360 {n k : ℕ} (hn : 329 ≤ n) (ht : n ≤ 360)
    {p : ℝ} (hp : p ∈ Icc (380/1000:ℝ) (445/1000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  apply finite_floor_reserve_of_grid_from_289 (a:=19000) (len:=3250) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    (by simpa only [earlyStrip, Nat.reduceAdd] using midStrips_verified hn ht) _ phase
  norm_num [gridDen]; constructor <;> linarith only [hp.1,hp.2]

-- On this grid point the certified upper score lies between 0.40968 and 0.40971.
-- The stricter endpoint budget would reject it.
example :
    let n := 344
    let a := 20976
    let k := 144
    let hi := sqrtHi n a a gridDen
    let f := relativeCdfUpper n a gridDen k
    let g := gaussianTicks ((k:ℤ)*gridDen-(n:ℤ)*a) (sqrtLo n a a gridDen) hi
    pointPass n k a = true ∧
      40968*unit^2*denomLo a a gridDen < 200000*gridDen*hi*(f-g) := by
  decide +kernel

end BerryEsseen.BinaryGrid
