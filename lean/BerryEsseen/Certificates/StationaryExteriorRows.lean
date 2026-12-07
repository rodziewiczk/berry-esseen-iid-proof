module
public import BerryEsseen.Certificates.BinaryEndpointCell
public import BerryEsseen.Certificates.BinarySqrtGrid
public import BerryEsseen.Certificates.BinomialRelativeMass
@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

/-- Evaluate the binomial CDF at this exact rational endpoint; the same
endpoint supplies the Gaussian location and the probability normalization. -/
def exteriorPoint (n k a : ℕ) : Bool :=
  let d := 10000
  let hi := sqrtHi n a a d
  withinBudgetAt 4093 d hi (relativeCdfUpper n a d k)
    (gaussianTicks ((k:ℤ)*d-(n:ℤ)*a) (sqrtLo n a a d) hi) (denomLo a a d)

theorem exteriorPoint_sound {n k a : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (ha : 0 < a) (had : a < 10000) (accept : exteriorPoint n k a = true) :
    binaryRightScore ((a:ℝ)/10000) n k ≤ 4093/10000 := by
  let p := (a:ℝ)/10000
  have hp : p ∈ Ioo (0:ℝ) 1 := by
    constructor
    · dsimp [p]; positivity
    · apply (div_lt_iff₀ (by norm_num : (0:ℝ)<10000)).2
      simpa using (Nat.cast_lt (α:=ℝ)).2 had
  have exactP : (10000:ℝ)*p = a := by dsimp [p];ring
  have span := sqrtGrid_sound (n:=n) (a:=a) (b:=a) (d:=10000) le_rfl had.le hp exactP.ge exactP.le
  apply withinBudgetAt_sound (target:=4093) (d:=10000) (by decide) hp span.2 _
    (gaussianTicks_sound (by decide : 0<10000) hn hp exactP.le span)
    (denomLo_sound had.le exactP.ge exactP.le) accept
  exact relativeCdfUpper_sound ha had hk

/-- A phase at most 0.63 forces the only possible count to be the floor of
the mean at the upper endpoint of a probability interval of width 1/10000. -/
def exteriorCell (n a : ℕ) : Bool :=
  let k := n*(a+1)/10000
  decide (100*n*a > (100*k+63)*10000) ||
    (exteriorPoint n k a && exteriorPoint n k (a+1))

def exteriorStrip (n a len : ℕ) : Bool :=
  (List.range len).all fun t => exteriorCell n (a+t)

def exteriorTwosides (n : ℕ) : Bool :=
  exteriorStrip n 3940 40 && exteriorStrip n 4360 20

end BerryEsseen.BinaryGrid
