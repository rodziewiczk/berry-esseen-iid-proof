module

public import BerryEsseen.Analysis.FiniteFloorReserve
public import BerryEsseen.Certificates.FiniteFloorEarlyPoints

/-! # The positive binomial floor score at indices 394–399 -/

public section
namespace BerryEsseen.BinaryGrid
open Set FiniteFloor

/-- The extra endpoint rows extend the positive score comparison to all
probabilities from 0.380 through 0.445 at sample sizes 394–399. -/
theorem finite_floor_reserve_394_through_399 {n k : ℕ} (hn : 394 ≤ n) (ht : n ≤ 399)
    {p : ℝ} (hp : p ∈ Icc (380/1000:ℝ) (445/1000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  apply finite_floor_reserve_of_grid (a:=19000) (len:=3250) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by simpa only [earlyStrip, Nat.reduceAdd] using earlyStrips_verified hn ht) _ phase
  norm_num [gridDen]; constructor <;> linarith only [hp.1,hp.2]

end BerryEsseen.BinaryGrid
