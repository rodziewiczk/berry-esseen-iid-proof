module

public import BerryEsseen.Certificates.FiniteFloorPoints

/-! # Directed binomial endpoint checks for the six sample sizes below 400

The probability mesh runs from 0.380 to 0.445. Its extra endpoints
include the two outer rows still present at the smallest indices. -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.FiniteFloor

def earlyStrip (n : ℕ) : Bool :=
  (List.range 3251).all fun j => gridPoint n (19000+j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem strip394 : earlyStrip 394 = true := by decide +kernel
private theorem strip395 : earlyStrip 395 = true := by decide +kernel
private theorem strip396 : earlyStrip 396 = true := by decide +kernel
private theorem strip397 : earlyStrip 397 = true := by decide +kernel
private theorem strip398 : earlyStrip 398 = true := by decide +kernel
private theorem strip399 : earlyStrip 399 = true := by decide +kernel

theorem earlyStrips_verified {n : ℕ} (hn : 394 ≤ n) (ht : n ≤ 399) : earlyStrip n = true := by
  interval_cases n
  exacts [strip394,strip395,strip396,strip397,strip398,strip399]

end BerryEsseen.BinaryGrid.FiniteFloor
