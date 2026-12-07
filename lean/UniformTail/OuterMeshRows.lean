module
public import UniformTail.OuterMeshCheck

@[expose] public section
open Real Set
namespace Sharp.UniformTail
open BerryEsseen.BinaryGrid

/-- At larger indices the defect budget shrinks the two outer strips.
Inside [0.38,0.47] the signed central mesh already supplies the bound. -/
def outerLow (n : ℕ) : ℕ :=
  if 170 ≤ n then 3600 else if 100 ≤ n then 3300 else 2700

def outerHigh (n : ℕ) : ℕ :=
  if 170 ≤ n then 4700 else if 100 ≤ n then 5000 else 5050

def outerRow (n : ℕ) : Bool :=
  outerStrip n (outerLow n) (3800-outerLow n) &&
    (decide (outerHigh n = 4700) || outerStrip n 4700 (outerHigh n-4700))

end Sharp.UniformTail
