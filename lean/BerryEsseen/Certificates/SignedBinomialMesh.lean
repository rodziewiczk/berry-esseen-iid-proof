module

public import BerryEsseen.Certificates.BinaryEndpointCell
public import BerryEsseen.Certificates.BinarySqrtGrid
public import BerryEsseen.Certificates.BinomialRelativeMass

/-! # Directed endpoint scores for both counts next to the mean

An optimizer with zero conditional sign variance is binomial. The acquired
threshold allows displacements on either side of the mean. At an endpoint
of a mesh cell its count can only be the integer below or above the mean.
The integer guards discard only displacements larger than 0.65. -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

abbrev denominator : ℕ := 20000

/-- Directed upper price 0.409685 at the rational probability `a/20000`. -/
def pointPass (n k a : ℕ) : Bool :=
  let d := denominator
  let hi := sqrtHi n a a d
  let f := relativeCdfUpper n a d k
  let g := gaussianTicks ((k:ℤ)*d-(n:ℤ)*a) (sqrtLo n a a d) hi
  decide (2000000*d*hi*(f-g) ≤ 409685*unit^2*denomLo a a d)

/-- Outside the closed guard the candidate count cannot serve the cell. -/
def candidate (n k a : ℕ) : Bool :=
  decide ((100*k+65)*denominator < 100*n*a ∨ 100*n*a+65*denominator < 100*k*denominator)
    || pointPass n k a

def endpoint (n a : ℕ) : Bool :=
  let k := n*a/denominator
  candidate n k a && candidate n (k+1) a

/-- All endpoints of the closed central row range [0.38, 0.47]. -/
def strip (n : ℕ) : Bool :=
  (List.range 1801).all fun j => endpoint n (7600+j)

end BerryEsseen.BinaryGrid.SignedMesh
