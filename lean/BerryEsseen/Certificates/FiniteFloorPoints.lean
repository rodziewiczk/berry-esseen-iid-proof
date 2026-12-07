module

public import BerryEsseen.Certificates.StationaryExteriorRows

/-! # Endpoint evaluations for the binomial floor at sample sizes 400–420

The grid extends from 0.384 to 0.442 in steps of 1/50000.
An endpoint can contribute only when its displacement from the count lies
between -0.01 and 0.64. The simultaneous endpoint bounds below are in units
of one hundred-thousandth. -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.FiniteFloor

abbrev gridDen : ℕ := 50000

def pointPass (n k a : ℕ) : Bool :=
  let d := gridDen
  let hi := sqrtHi n a a d
  let f := relativeCdfUpper n a d k
  let g := gaussianTicks ((k:ℤ)*d-(n:ℤ)*a) (sqrtLo n a a d) hi
  decide (200000*d*hi*(f-g) ≤ 40971*unit^2*denomLo a a d)

def gridPoint (n a : ℕ) : Bool :=
  let k := (100*n*a+gridDen)/(100*gridDen)
  decide ((100*k+64)*gridDen < 100*n*a) || pointPass n k a

def floorStrip (n : ℕ) : Bool :=
  (List.range 2901).all fun j => gridPoint n (19200+j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem strip400 : floorStrip 400 = true := by decide +kernel
private theorem strip401 : floorStrip 401 = true := by decide +kernel
private theorem strip402 : floorStrip 402 = true := by decide +kernel
private theorem strip403 : floorStrip 403 = true := by decide +kernel
private theorem strip404 : floorStrip 404 = true := by decide +kernel
private theorem strip405 : floorStrip 405 = true := by decide +kernel
private theorem strip406 : floorStrip 406 = true := by decide +kernel
private theorem strip407 : floorStrip 407 = true := by decide +kernel
private theorem strip408 : floorStrip 408 = true := by decide +kernel
private theorem strip409 : floorStrip 409 = true := by decide +kernel
private theorem strip410 : floorStrip 410 = true := by decide +kernel
private theorem strip411 : floorStrip 411 = true := by decide +kernel
private theorem strip412 : floorStrip 412 = true := by decide +kernel
private theorem strip413 : floorStrip 413 = true := by decide +kernel
private theorem strip414 : floorStrip 414 = true := by decide +kernel
private theorem strip415 : floorStrip 415 = true := by decide +kernel
private theorem strip416 : floorStrip 416 = true := by decide +kernel
private theorem strip417 : floorStrip 417 = true := by decide +kernel
private theorem strip418 : floorStrip 418 = true := by decide +kernel
private theorem strip419 : floorStrip 419 = true := by decide +kernel
private theorem strip420 : floorStrip 420 = true := by decide +kernel

theorem strips_verified {n : ℕ} (hn : 400 ≤ n) (ht : n ≤ 420) : floorStrip n = true := by
  interval_cases n
  exacts [strip400, strip401, strip402, strip403, strip404,
    strip405, strip406, strip407, strip408, strip409,
    strip410, strip411, strip412, strip413, strip414,
    strip415, strip416, strip417, strip418, strip419,
    strip420]

end BerryEsseen.BinaryGrid.FiniteFloor
