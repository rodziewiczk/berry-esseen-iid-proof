module

public import BerryEsseen.Certificates.FiniteFloorEarlyPoints

/-! # Directed binomial floor checks at sample sizes 329 through 360

Each strip checks the eligible floor counts at the 3,251 mesh endpoints
covering the closed probability interval from 0.380 to 0.445. -/

public section
namespace BerryEsseen.BinaryGrid.FiniteFloor

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem strip329 : earlyStrip 329 = true := by decide +kernel
private theorem strip330 : earlyStrip 330 = true := by decide +kernel
private theorem strip331 : earlyStrip 331 = true := by decide +kernel
private theorem strip332 : earlyStrip 332 = true := by decide +kernel
private theorem strip333 : earlyStrip 333 = true := by decide +kernel
private theorem strip334 : earlyStrip 334 = true := by decide +kernel
private theorem strip335 : earlyStrip 335 = true := by decide +kernel
private theorem strip336 : earlyStrip 336 = true := by decide +kernel
private theorem strip337 : earlyStrip 337 = true := by decide +kernel
private theorem strip338 : earlyStrip 338 = true := by decide +kernel
private theorem strip339 : earlyStrip 339 = true := by decide +kernel
private theorem strip340 : earlyStrip 340 = true := by decide +kernel
private theorem strip341 : earlyStrip 341 = true := by decide +kernel
private theorem strip342 : earlyStrip 342 = true := by decide +kernel
private theorem strip343 : earlyStrip 343 = true := by decide +kernel
private theorem strip344 : earlyStrip 344 = true := by decide +kernel
private theorem strip345 : earlyStrip 345 = true := by decide +kernel
private theorem strip346 : earlyStrip 346 = true := by decide +kernel
private theorem strip347 : earlyStrip 347 = true := by decide +kernel
private theorem strip348 : earlyStrip 348 = true := by decide +kernel
private theorem strip349 : earlyStrip 349 = true := by decide +kernel
private theorem strip350 : earlyStrip 350 = true := by decide +kernel
private theorem strip351 : earlyStrip 351 = true := by decide +kernel
private theorem strip352 : earlyStrip 352 = true := by decide +kernel
private theorem strip353 : earlyStrip 353 = true := by decide +kernel
private theorem strip354 : earlyStrip 354 = true := by decide +kernel
private theorem strip355 : earlyStrip 355 = true := by decide +kernel
private theorem strip356 : earlyStrip 356 = true := by decide +kernel
private theorem strip357 : earlyStrip 357 = true := by decide +kernel
private theorem strip358 : earlyStrip 358 = true := by decide +kernel
private theorem strip359 : earlyStrip 359 = true := by decide +kernel
private theorem strip360 : earlyStrip 360 = true := by decide +kernel

theorem midStrips_verified {n : ℕ} (hn : 329 ≤ n) (ht : n ≤ 360) :
    earlyStrip n = true := by
  interval_cases n
  exacts [strip329, strip330, strip331, strip332, strip333, strip334,
    strip335, strip336, strip337, strip338, strip339, strip340,
    strip341, strip342, strip343, strip344, strip345, strip346,
    strip347, strip348, strip349, strip350, strip351, strip352,
    strip353, strip354, strip355, strip356, strip357, strip358,
    strip359, strip360]

end BerryEsseen.BinaryGrid.FiniteFloor
