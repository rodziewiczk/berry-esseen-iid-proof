module

public import BerryEsseen.Analysis.FiniteFloorEarlyReserve

/-! # Finite binomial floor comparison down to 361

The interpolation bound for a probability cell uses only `361 ≤ n ≤ 420`.
The directed endpoint checks below cover its remaining sample sizes on the
same closed probability and displacement intervals as the checks at 394–399.
-/

@[expose] public section
namespace BerryEsseen.BinaryGrid
open Set FiniteFloor

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem strip393 : earlyStrip 393 = true := by decide +kernel
private theorem strip392 : earlyStrip 392 = true := by decide +kernel
private theorem strip391 : earlyStrip 391 = true := by decide +kernel
private theorem strip390 : earlyStrip 390 = true := by decide +kernel
private theorem strip389 : earlyStrip 389 = true := by decide +kernel
private theorem strip388 : earlyStrip 388 = true := by decide +kernel
private theorem strip387 : earlyStrip 387 = true := by decide +kernel
private theorem strip386 : earlyStrip 386 = true := by decide +kernel
private theorem strip385 : earlyStrip 385 = true := by decide +kernel
private theorem strip384 : earlyStrip 384 = true := by decide +kernel
private theorem strip383 : earlyStrip 383 = true := by decide +kernel
private theorem strip382 : earlyStrip 382 = true := by decide +kernel
private theorem strip381 : earlyStrip 381 = true := by decide +kernel
private theorem strip380 : earlyStrip 380 = true := by decide +kernel
private theorem strip379 : earlyStrip 379 = true := by decide +kernel
private theorem strip378 : earlyStrip 378 = true := by decide +kernel
private theorem strip377 : earlyStrip 377 = true := by decide +kernel
private theorem strip376 : earlyStrip 376 = true := by decide +kernel
private theorem strip375 : earlyStrip 375 = true := by decide +kernel
private theorem strip374 : earlyStrip 374 = true := by decide +kernel
private theorem strip373 : earlyStrip 373 = true := by decide +kernel
private theorem strip372 : earlyStrip 372 = true := by decide +kernel
private theorem strip371 : earlyStrip 371 = true := by decide +kernel
private theorem strip370 : earlyStrip 370 = true := by decide +kernel
private theorem strip369 : earlyStrip 369 = true := by decide +kernel
private theorem strip368 : earlyStrip 368 = true := by decide +kernel
private theorem strip367 : earlyStrip 367 = true := by decide +kernel
private theorem strip366 : earlyStrip 366 = true := by decide +kernel
private theorem strip365 : earlyStrip 365 = true := by decide +kernel
private theorem strip364 : earlyStrip 364 = true := by decide +kernel
private theorem strip363 : earlyStrip 363 = true := by decide +kernel
private theorem strip362 : earlyStrip 362 = true := by decide +kernel
private theorem strip361 : earlyStrip 361 = true := by decide +kernel

private theorem lowerStrips_verified {n : ℕ} (hn : 361 ≤ n) (ht : n ≤ 393) :
    earlyStrip n = true := by
  interval_cases n
  exacts [strip361, strip362, strip363, strip364, strip365, strip366,
    strip367, strip368, strip369, strip370, strip371, strip372,
    strip373, strip374, strip375, strip376, strip377, strip378,
    strip379, strip380, strip381, strip382, strip383, strip384,
    strip385, strip386, strip387, strip388, strip389, strip390,
    strip391, strip392, strip393]

/-- On the closed probability interval from 0.380 through 0.445 the positive
floor score pays the manuscript reserve, throughout the displacement interval
from zero through 0.63, for all 39 sample sizes from 361 through 399. -/
theorem finite_floor_reserve_361_through_399 {n k : ℕ} (hn : 361 ≤ n) (ht : n ≤ 399)
    {p : ℝ} (hp : p ∈ Icc (380/1000:ℝ) (445/1000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases high : 394 ≤ n
  · exact finite_floor_reserve_394_through_399 high ht hp phase
  apply finite_floor_reserve_of_grid (a:=19000) (len:=3250) hn (by omega)
    (by decide) (by decide) (by decide)
    (by simpa only [earlyStrip, Nat.reduceAdd] using lowerStrips_verified hn (by omega)) _ phase
  norm_num [gridDen]; constructor <;> linarith only [hp.1,hp.2]

end BerryEsseen.BinaryGrid
