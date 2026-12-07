module

public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Certificates.PrawitzQuadrature

/-!
# Kernel-Verified Dual Polynomial Certificate for One Summand (`n = 1`)

This module formalizes and verifies in Lean's kernel the 150-cell rational dual
polynomial certificate (`j:finite:n1-dual`, witness `N1-dual.json` SHA-256
`5d49872f1a5ebb92c4855dd64e33230b2b16188a11c3472d8f6d15ebc8c6727b`) covering `[-2, 1]`:

For every `x ∈ [-2, 1]`, there exist real numbers `b`, `L_a`, `u`, `v` such that
`x ≤ b`, `L_a ≤ gaussianCDF x`, and for every `y : ℝ`,
`0 ≤ L_a - v + u * y + v * y^2 + (2 / 5) * |y|^3 - (Set.Iic b).indicator 1 y`.

All executable checks operate exclusively on `Bool`, `Nat`, and `SInt` primitives
from `FourierIntervalBounds`, so kernel `Eq.refl true` verification runs natively
with zero Mathlib typeclass dependencies.
-/

@[expose] public section

open Set

namespace BerryEsseen

/-- Equality test `a.toInt = b.toInt` on `SInt` built from `SInt.ble`. -/
@[inline] def SInt.beqVal (a b : SInt) : Bool :=
  SInt.ble a b && SInt.ble b a

theorem SInt.beqVal_iff_toInt_eq (a b : SInt) :
    SInt.beqVal a b = true ↔ a.toInt = b.toInt := by
  unfold SInt.beqVal
  rw [Bool.and_eq_true, SInt.ble_iff_toInt_le, SInt.ble_iff_toInt_le]
  omega

/-- Kernel-reducible universal list predicate. -/
def n1ListAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && n1ListAll p xs

theorem n1ListAll_iff {α : Type} {p : α → Bool} {xs : List α} :
    n1ListAll p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [n1ListAll]
  | cons x xs ih => simp [n1ListAll, ih]

/-- One cell of the `n = 1` dual certificate on `[a50 / 50, b50 / 50]`, with
`L_a = La12 / 10^12`, `u = u9 / 10^9`, `v = v9 / 10^9`, and contiguous `1 / 400`-grid
subinterval partitions of `[-10, 0]` and `[0, 10]`. -/
structure N1DualCell where
  a50 : SInt
  b50 : SInt
  La12 : SInt
  u9 : SInt
  v9 : SInt
  negIntervals : List (SInt × SInt)
  posIntervals : List (SInt × SInt)

/-- Shorthand unscaled `SInt` multiplication. -/
@[inline] def smulI (a b : SInt) : SInt := SInt.mulUnscaled a b
/-- Shorthand `SInt` addition. -/
@[inline] def saddI (a b : SInt) : SInt := SInt.add a b
/-- Shorthand `SInt` subtraction. -/
@[inline] def ssubI (a b : SInt) : SInt := SInt.sub a b
/-- Shorthand nonnegative `SInt` constant. -/
@[inline] def snatI (n : Nat) : SInt := SInt.ofNatUnscaled n

/-- Integer-scaled degree-7 alternating Gaussian integral numerator (`m = 2`, `0 ≤ a`):
`262500000000000 * gaussHalfIntPoly 4 (z / 50)`. -/
def gaussHalfInt4SInt (z : SInt) : SInt :=
  let z2 := smulI z z
  let z3 := smulI z2 z
  let z5 := smulI z3 z2
  let z7 := smulI z5 z2
  ssubI
    (saddI
      (ssubI (smulI (snatI 5250000000000) z) (smulI (snatI 350000000) z3))
      (smulI (snatI 21000) z5))
    z7

/-- Integer-scaled degree-9 alternating Gaussian integral numerator (`m = 2`, `a < 0`):
`47250000000000000000 * gaussHalfIntPoly 5 (z / 50)`. -/
def gaussHalfInt5SInt (z : SInt) : SInt :=
  let z2 := smulI z z
  let z3 := smulI z2 z
  let z5 := smulI z3 z2
  let z7 := smulI z5 z2
  let z9 := smulI z7 z2
  saddI
    (ssubI
      (saddI
        (ssubI (smulI (snatI 945000000000000000) z) (smulI (snatI 63000000000000) z3))
        (smulI (snatI 3780000000) z5))
      (smulI (snatI 180000) z7))
    (smulI (snatI 7) z9)

/-- Pure-`SInt` check implying `(La12.toInt : ℝ) / 10^12 ≤ gaussianCDF ((a50.toInt : ℝ) / 50)`. -/
def checkGaussianLower2SInt (a50 La12 : SInt) : Bool :=
  if SInt.ble SInt.zero a50 then
    let g := gaussHalfInt4SInt a50
    SInt.ble SInt.zero g &&
      SInt.ble (smulI (snatI 525000000000000) La12)
        (saddI (snatI 262500000000000000000000000) (smulI (snatI 797884560802) g))
  else
    let g := gaussHalfInt5SInt (SInt.negate a50)
    SInt.ble (smulI (snatI 94500000000000000000) La12)
      (ssubI (snatI 47250000000000000000000000000000) (smulI (snatI 797884560804) g))

/-- Pure-`SInt` cubic Bernstein check on `[l400 / 400, r400 / 400]`. -/
def checkCubicBernstein400SInt (c0_12 c1_12 c2_12 c3_12 l400 r400 : SInt) : Bool :=
  let h := ssubI r400 l400
  let l2 := smulI l400 l400
  let l3 := smulI l2 l400
  let h2 := smulI h h
  let h3 := smulI h2 h
  let d0 := saddI
    (saddI (smulI c0_12 (snatI 64000000)) (smulI (smulI c1_12 (snatI 160000)) l400))
    (saddI (smulI (smulI c2_12 (snatI 400)) l2) (smulI c3_12 l3))
  let d1h := smulI
    (saddI
      (saddI (smulI c1_12 (snatI 160000)) (smulI (smulI c2_12 (snatI 800)) l400))
      (smulI (smulI c3_12 (snatI 3)) l2))
    h
  let d2h2 := smulI
    (saddI (smulI c2_12 (snatI 400)) (smulI (smulI c3_12 (snatI 3)) l400))
    h2
  let d3h3 := smulI c3_12 h3
  SInt.blt l400 r400 &&
    SInt.ble SInt.zero d0 &&
    SInt.ble SInt.zero (saddI (smulI (snatI 3) d0) d1h) &&
    SInt.ble SInt.zero (saddI (saddI (smulI (snatI 3) d0) (smulI (snatI 2) d1h)) d2h2) &&
    SInt.ble SInt.zero (saddI (saddI d0 d1h) (saddI d2h2 d3h3))

/-- Subinterval check on `[l400 / 400, r400 / 400]`, requiring the subinterval not to
straddle `b = b50 / 50 = (8 * b50) / 400`. -/
def checkDualSubintervalSInt (b50 La12 u9 v9 c3_12 : SInt) (iv : SInt × SInt) : Bool :=
  let b400 := smulI (snatI 8) b50
  let u12 := smulI (snatI 1000) u9
  let v12 := smulI (snatI 1000) v9
  if SInt.ble iv.2 b400 then
    checkCubicBernstein400SInt (ssubI (ssubI La12 v12) (snatI 1000000000000)) u12 v12 c3_12
      iv.1 iv.2
  else if SInt.ble b400 iv.1 then
    checkCubicBernstein400SInt (ssubI La12 v12) u12 v12 c3_12 iv.1 iv.2
  else
    false

/-- Contiguous subinterval cover check from `cur` to `target`. -/
def checkContiguousIntervalsSInt (cur target : SInt) : List (SInt × SInt) → Bool
  | [] => false
  | (l, r) :: xs =>
      SInt.beqVal l cur && SInt.blt l r &&
        match xs with
        | [] => SInt.beqVal r target
        | _ :: _ => checkContiguousIntervalsSInt r target xs
termination_by structural xs => xs

/-- Left-ray check on `y = -10 - s` (`s ≥ 0`, `1_{y ≤ b} = 1`, `|y|^3 = -y^3`). -/
def checkLeftTailSInt (La12 u9 v9 : SInt) : Bool :=
  let c0 := ssubI (ssubI La12 (smulI (snatI 1000) v9)) (snatI 1000000000000)
  let c1 := smulI (snatI 1000) u9
  let c2 := smulI (snatI 1000) v9
  let c3 : SInt := ⟨true, 400000000000⟩
  let T0 := ssubI (saddI (ssubI c0 (smulI (snatI 10) c1)) (smulI (snatI 100) c2))
    (smulI (snatI 1000) c3)
  let T1 := SInt.negate (saddI (ssubI c1 (smulI (snatI 20) c2)) (smulI (snatI 300) c3))
  let T2 := ssubI c2 (smulI (snatI 30) c3)
  let T3 := SInt.negate c3
  SInt.ble SInt.zero T0 && SInt.ble SInt.zero T1 &&
    SInt.ble SInt.zero T2 && SInt.ble SInt.zero T3

/-- Right-ray check on `y = 10 + s` (`s ≥ 0`, `1_{y ≤ b} = 0`, `|y|^3 = y^3`). -/
def checkRightTailSInt (La12 u9 v9 : SInt) : Bool :=
  let c0 := ssubI La12 (smulI (snatI 1000) v9)
  let c1 := smulI (snatI 1000) u9
  let c2 := smulI (snatI 1000) v9
  let c3 : SInt := ⟨false, 400000000000⟩
  let T0 := saddI (saddI c0 (smulI (snatI 10) c1))
    (saddI (smulI (snatI 100) c2) (smulI (snatI 1000) c3))
  let T1 := saddI (saddI c1 (smulI (snatI 20) c2)) (smulI (snatI 300) c3)
  let T2 := saddI c2 (smulI (snatI 30) c3)
  let T3 := c3
  SInt.ble SInt.zero T0 && SInt.ble SInt.zero T1 &&
    SInt.ble SInt.zero T2 && SInt.ble SInt.zero T3

/-- Explicit closed-event check at `y = b = b50 / 50` (`1_{b ≤ b} = 1`). -/
def checkClosedAtomAtBSInt (b50 La12 u9 v9 : SInt) : Bool :=
  let c3 : SInt := if SInt.ble SInt.zero b50 then ⟨false, 400000000000⟩ else ⟨true, 400000000000⟩
  let b2 := smulI b50 b50
  let b3 := smulI b2 b50
  let v12 := smulI (snatI 1000) v9
  let term0 := smulI (ssubI (ssubI La12 v12) (snatI 1000000000000)) (snatI 125000)
  let term1 := smulI (smulI (snatI 2500000) u9) b50
  let term2 := smulI (smulI (snatI 50000) v9) b2
  let term3 := smulI c3 b3
  SInt.ble SInt.zero (saddI (saddI term0 term1) (saddI term2 term3))

/-- Complete executable check of a single `n = 1` dual cell. -/
def checkN1DualCell (c : N1DualCell) : Bool :=
  (SInt.ble ⟨true, 100⟩ c.a50 && SInt.blt c.a50 c.b50 && SInt.ble c.b50 ⟨false, 50⟩) &&
    checkGaussianLower2SInt c.a50 c.La12 &&
    checkContiguousIntervalsSInt ⟨true, 4000⟩ SInt.zero c.negIntervals &&
    n1ListAll (checkDualSubintervalSInt c.b50 c.La12 c.u9 c.v9 ⟨true, 400000000000⟩)
      c.negIntervals &&
    checkContiguousIntervalsSInt SInt.zero ⟨false, 4000⟩ c.posIntervals &&
    n1ListAll (checkDualSubintervalSInt c.b50 c.La12 c.u9 c.v9 ⟨false, 400000000000⟩)
      c.posIntervals &&
    checkLeftTailSInt c.La12 c.u9 c.v9 &&
    checkRightTailSInt c.La12 c.u9 c.v9 &&
    checkClosedAtomAtBSInt c.b50 c.La12 c.u9 c.v9

/-- Contiguous cell-list checker from `cur50` to `target50`. -/
def checkN1DualCellCover (cur50 target50 : SInt) : List N1DualCell → Bool
  | [] => false
  | c :: rest =>
      SInt.beqVal c.a50 cur50 && checkN1DualCell c &&
        match rest with
        | [] => SInt.beqVal c.b50 target50
        | _ :: _ => checkN1DualCellCover c.b50 target50 rest
termination_by structural cells => cells

def n1DualChunk0 : List N1DualCell := [
  { a50 := ⟨true, 100⟩, b50 := ⟨true, 99⟩, La12 := ⟨false, 7760106932⟩,
    u9 := ⟨true, 58903691⟩, v9 := ⟨true, 223874237⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 792⟩), (⟨true, 792⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 99⟩, b50 := ⟨true, 98⟩, La12 := ⟨false, 10368798049⟩,
    u9 := ⟨true, 62239957⟩, v9 := ⟨true, 218933906⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 784⟩), (⟨true, 784⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 98⟩, b50 := ⟨true, 97⟩, La12 := ⟨false, 12884426758⟩,
    u9 := ⟨true, 68123982⟩, v9 := ⟨true, 215724939⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 776⟩), (⟨true, 776⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 97⟩, b50 := ⟨true, 96⟩, La12 := ⟨false, 15319549156⟩,
    u9 := ⟨true, 71690308⟩, v9 := ⟨true, 210892362⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 768⟩), (⟨true, 768⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 96⟩, b50 := ⟨true, 95⟩, La12 := ⟨false, 17685931582⟩,
    u9 := ⟨true, 75910592⟩, v9 := ⟨true, 208589673⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 760⟩), (⟨true, 760⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 95⟩, b50 := ⟨true, 94⟩, La12 := ⟨false, 19994598808⟩,
    u9 := ⟨true, 81697158⟩, v9 := ⟨true, 203238570⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 752⟩), (⟨true, 752⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 94⟩, b50 := ⟨true, 93⟩, La12 := ⟨false, 22255879718⟩,
    u9 := ⟨true, 85558497⟩, v9 := ⟨true, 198547129⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 744⟩), (⟨true, 744⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 93⟩, b50 := ⟨true, 92⟩, La12 := ⟨false, 24479450564⟩,
    u9 := ⟨true, 90110214⟩, v9 := ⟨true, 196449402⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 736⟩), (⟨true, 736⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 92⟩, b50 := ⟨true, 91⟩, La12 := ⟨false, 26674375872⟩,
    u9 := ⟨true, 96299541⟩, v9 := ⟨true, 191406008⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 728⟩), (⟨true, 728⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 91⟩, b50 := ⟨true, 90⟩, La12 := ⟨false, 28849147111⟩,
    u9 := ⟨true, 101067267⟩, v9 := ⟨true, 189475499⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 720⟩), (⟨true, 720⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 90⟩, b50 := ⟨true, 89⟩, La12 := ⟨false, 31011719191⟩,
    u9 := ⟨true, 105300670⟩, v9 := ⟨true, 184970852⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 712⟩), (⟨true, 712⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 89⟩, b50 := ⟨true, 88⟩, La12 := ⟨false, 33169544887⟩,
    u9 := ⟨true, 112495344⟩, v9 := ⟨true, 182914543⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 704⟩), (⟨true, 704⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 88⟩, b50 := ⟨true, 87⟩, La12 := ⟨false, 35329607258⟩,
    u9 := ⟨true, 116917247⟩, v9 := ⟨true, 178526844⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 696⟩), (⟨true, 696⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 87⟩, b50 := ⟨true, 86⟩, La12 := ⟨false, 37498450158⟩,
    u9 := ⟨true, 121402206⟩, v9 := ⟨true, 174168990⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 688⟩), (⟨true, 688⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 86⟩, b50 := ⟨true, 85⟩, La12 := ⟨false, 39682206906⟩,
    u9 := ⟨true, 128957531⟩, v9 := ⟨true, 172504036⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 680⟩), (⟨true, 680⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 85⟩, b50 := ⟨true, 84⟩, La12 := ⟨false, 41886627186⟩,
    u9 := ⟨true, 133615059⟩, v9 := ⟨true, 168263903⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 672⟩), (⟨true, 672⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 84⟩, b50 := ⟨true, 83⟩, La12 := ⟨false, 44117102272⟩,
    u9 := ⟨true, 141385068⟩, v9 := ⟨true, 166906864⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 664⟩), (⟨true, 664⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 83⟩, b50 := ⟨true, 82⟩, La12 := ⟨false, 46378688625⟩,
    u9 := ⟨true, 146203221⟩, v9 := ⟨true, 162784493⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 656⟩), (⟨true, 656⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 82⟩, b50 := ⟨true, 81⟩, La12 := ⟨false, 48676129957⟩,
    u9 := ⟨true, 154163839⟩, v9 := ⟨true, 161737476⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 648⟩), (⟨true, 648⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 81⟩, b50 := ⟨true, 80⟩, La12 := ⟨false, 51013877807⟩,
    u9 := ⟨true, 159131292⟩, v9 := ⟨true, 157731984⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 640⟩), (⟨true, 640⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 80⟩, b50 := ⟨true, 79⟩, La12 := ⟨false, 53396110721⟩,
    u9 := ⟨true, 167259758⟩, v9 := ⟨true, 156995481⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 632⟩), (⟨true, 632⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 79⟩, b50 := ⟨true, 78⟩, La12 := ⟨false, 55826752081⟩,
    u9 := ⟨true, 174765904⟩, v9 := ⟨true, 153536162⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 624⟩), (⟨true, 624⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 78⟩, b50 := ⟨true, 77⟩, La12 := ⟨false, 58309486654⟩,
    u9 := ⟨true, 180642586⟩, v9 := ⟨true, 152677808⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 616⟩), (⟨true, 616⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 77⟩, b50 := ⟨true, 76⟩, La12 := ⟨false, 60847775927⟩,
    u9 := ⟨true, 188276356⟩, v9 := ⟨true, 149469724⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 608⟩), (⟨true, 608⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 76⟩, b50 := ⟨true, 75⟩, La12 := ⟨false, 63444872283⟩,
    u9 := ⟨true, 196668442⟩, v9 := ⟨true, 149439149⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 600⟩), (⟨true, 600⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 75⟩, b50 := ⟨true, 74⟩, La12 := ⟨false, 66103832079⟩,
    u9 := ⟨true, 204407312⟩, v9 := ⟨true, 146554906⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 592⟩), (⟨true, 592⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 74⟩, b50 := ⟨true, 73⟩, La12 := ⟨false, 68827527675⟩,
    u9 := ⟨true, 212895411⟩, v9 := ⟨true, 146914302⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 584⟩), (⟨true, 584⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 73⟩, b50 := ⟨true, 72⟩, La12 := ⟨false, 71618658485⟩,
    u9 := ⟨true, 220726347⟩, v9 := ⟨true, 144345223⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 576⟩), (⟨true, 576⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 72⟩, b50 := ⟨true, 71⟩, La12 := ⟨false, 74479761087⟩,
    u9 := ⟨true, 229305227⟩, v9 := ⟨true, 145085627⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 568⟩), (⟨true, 568⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 71⟩, b50 := ⟨true, 70⟩, La12 := ⟨false, 77413218458⟩,
    u9 := ⟨true, 240198417⟩, v9 := ⟨true, 147137005⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 560⟩), (⟨true, 560⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] }
]

theorem n1DualChunk0_verified :
    checkN1DualCellCover ⟨true, 100⟩ ⟨true, 70⟩ n1DualChunk0 = true := by
  prawitz_kernel_rfl

def n1DualChunk1 : List N1DualCell := [
  { a50 := ⟨true, 70⟩, b50 := ⟨true, 69⟩, La12 := ⟨false, 80421268365⟩,
    u9 := ⟨true, 248180219⟩, v9 := ⟨true, 145107255⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 552⟩), (⟨true, 552⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 69⟩, b50 := ⟨true, 68⟩, La12 := ⟨false, 83506010987⟩,
    u9 := ⟨true, 259132472⟩, v9 := ⟨true, 147790972⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 544⟩), (⟨true, 544⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 68⟩, b50 := ⟨true, 67⟩, La12 := ⟨false, 86669415794⟩,
    u9 := ⟨true, 271690095⟩, v9 := ⟨true, 148904119⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 536⟩), (⟨true, 536⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 67⟩, b50 := ⟨true, 66⟩, La12 := ⟨false, 89913327733⟩,
    u9 := ⟨true, 284973132⟩, v9 := ⟨true, 153956223⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 528⟩), (⟨true, 528⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 66⟩, b50 := ⟨true, 65⟩, La12 := ⟨false, 93239472775⟩,
    u9 := ⟨true, 300639412⟩, v9 := ⟨true, 161331980⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 520⟩), (⟨true, 520⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 65⟩, b50 := ⟨true, 64⟩, La12 := ⟨false, 96649462854⟩,
    u9 := ⟨true, 327932450⟩, v9 := ⟨true, 175683270⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 512⟩), (⟨true, 512⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 64⟩, b50 := ⟨true, 63⟩, La12 := ⟨false, 100144800243⟩,
    u9 := ⟨true, 352997461⟩, v9 := ⟨true, 192562896⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 504⟩), (⟨true, 504⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 63⟩, b50 := ⟨true, 62⟩, La12 := ⟨false, 103726881412⟩,
    u9 := ⟨true, 371305805⟩, v9 := ⟨true, 204541669⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 496⟩), (⟨true, 496⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 62⟩, b50 := ⟨true, 61⟩, La12 := ⟨false, 107397000397⟩,
    u9 := ⟨true, 387242178⟩, v9 := ⟨true, 215103918⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 488⟩), (⟨true, 488⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 61⟩, b50 := ⟨true, 60⟩, La12 := ⟨false, 111156351725⟩,
    u9 := ⟨true, 403068523⟩, v9 := ⟨true, 222587837⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 480⟩), (⟨true, 480⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 60⟩, b50 := ⟨true, 59⟩, La12 := ⟨false, 115006032926⟩,
    u9 := ⟨true, 416421443⟩, v9 := ⟨true, 231883093⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 472⟩), (⟨true, 472⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 59⟩, b50 := ⟨true, 58⟩, La12 := ⟨false, 118947046666⟩,
    u9 := ⟨true, 429561216⟩, v9 := ⟨true, 241743080⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 464⟩), (⟨true, 464⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 58⟩, b50 := ⟨true, 57⟩, La12 := ⟨false, 122980302543⟩,
    u9 := ⟨true, 442395901⟩, v9 := ⟨true, 252156359⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 456⟩), (⟨true, 456⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 57⟩, b50 := ⟨true, 56⟩, La12 := ⟨false, 127106618559⟩,
    u9 := ⟨true, 454840277⟩, v9 := ⟨true, 263107427⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 448⟩), (⟨true, 448⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 56⟩, b50 := ⟨true, 55⟩, La12 := ⟨false, 131326722318⟩,
    u9 := ⟨true, 466816503⟩, v9 := ⟨true, 274577501⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 440⟩), (⟨true, 440⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 55⟩, b50 := ⟨true, 54⟩, La12 := ⟨false, 135641251968⟩,
    u9 := ⟨true, 476567761⟩, v9 := ⟨true, 282962096⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 432⟩), (⟨true, 432⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 54⟩, b50 := ⟨true, 53⟩, La12 := ⟨false, 140050756916⟩,
    u9 := ⟨true, 487590716⟩, v9 := ⟨true, 295297707⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 424⟩), (⟨true, 424⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 53⟩, b50 := ⟨true, 52⟩, La12 := ⟨false, 144555698345⟩,
    u9 := ⟨true, 497969604⟩, v9 := ⟨true, 308092033⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 416⟩), (⟨true, 416⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 52⟩, b50 := ⟨true, 51⟩, La12 := ⟨false, 149156449558⟩,
    u9 := ⟨true, 507654782⟩, v9 := ⟨true, 321321269⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 408⟩), (⟨true, 408⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 51⟩, b50 := ⟨true, 50⟩, La12 := ⟨false, 153853296172⟩,
    u9 := ⟨true, 514729265⟩, v9 := ⟨true, 335350386⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 400⟩), (⟨true, 400⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 50⟩, b50 := ⟨true, 49⟩, La12 := ⟨false, 158646436182⟩,
    u9 := ⟨true, 523012774⟩, v9 := ⟨true, 349325965⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 392⟩), (⟨true, 392⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 49⟩, b50 := ⟨true, 48⟩, La12 := ⟨false, 163535979930⟩,
    u9 := ⟨true, 529288705⟩, v9 := ⟨true, 368070912⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 384⟩), (⟨true, 384⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 48⟩, b50 := ⟨true, 47⟩, La12 := ⟨false, 168521949976⟩,
    u9 := ⟨true, 535552561⟩, v9 := ⟨true, 378624502⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 376⟩), (⟨true, 376⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 47⟩, b50 := ⟨true, 46⟩, La12 := ⟨false, 173604280921⟩,
    u9 := ⟨true, 540015701⟩, v9 := ⟨true, 398056141⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 368⟩), (⟨true, 368⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 46⟩, b50 := ⟨true, 45⟩, La12 := ⟨false, 178782819167⟩,
    u9 := ⟨true, 541669061⟩, v9 := ⟨true, 422313127⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 360⟩), (⟨true, 360⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 45⟩, b50 := ⟨true, 44⟩, La12 := ⟨false, 184057322669⟩,
    u9 := ⟨true, 544114342⟩, v9 := ⟨true, 438129303⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 352⟩), (⟨true, 352⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 44⟩, b50 := ⟨true, 43⟩, La12 := ⟨false, 189427460656⟩,
    u9 := ⟨true, 543174714⟩, v9 := ⟨true, 463053901⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 344⟩), (⟨true, 344⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 375⟩), (⟨false, 375⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 43⟩, b50 := ⟨true, 42⟩, La12 := ⟨false, 194892813369⟩,
    u9 := ⟨true, 541628041⟩, v9 := ⟨true, 483901081⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 336⟩), (⟨true, 336⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 250⟩), (⟨false, 250⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 42⟩, b50 := ⟨true, 41⟩, La12 := ⟨false, 200452871814⟩,
    u9 := ⟨true, 529786853⟩, v9 := ⟨true, 522196081⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 328⟩), (⟨true, 328⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 41⟩, b50 := ⟨true, 40⟩, La12 := ⟨false, 206107037547⟩,
    u9 := ⟨true, 508326544⟩, v9 := ⟨true, 571759880⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 320⟩), (⟨true, 320⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] }
]

theorem n1DualChunk1_verified :
    checkN1DualCellCover ⟨true, 70⟩ ⟨true, 40⟩ n1DualChunk1 = true := by
  prawitz_kernel_rfl

def n1DualChunk2 : List N1DualCell := [
  { a50 := ⟨true, 40⟩, b50 := ⟨true, 39⟩, La12 := ⟨false, 211854622504⟩,
    u9 := ⟨true, 493877152⟩, v9 := ⟨true, 602006469⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 312⟩), (⟨true, 312⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 39⟩, b50 := ⟨true, 38⟩, La12 := ⟨false, 217694848886⟩,
    u9 := ⟨true, 484533579⟩, v9 := ⟨true, 620597961⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 304⟩), (⟨true, 304⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 38⟩, b50 := ⟨true, 37⟩, La12 := ⟨false, 223626849118⟩,
    u9 := ⟨true, 475255614⟩, v9 := ⟨true, 636936976⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 296⟩), (⟨true, 296⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 37⟩, b50 := ⟨true, 36⟩, La12 := ⟨false, 229649665875⟩,
    u9 := ⟨true, 466059483⟩, v9 := ⟨true, 651381280⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 288⟩), (⟨true, 288⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 36⟩, b50 := ⟨true, 35⟩, La12 := ⟨false, 235762252203⟩,
    u9 := ⟨true, 455967358⟩, v9 := ⟨true, 666002115⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 280⟩), (⟨true, 280⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 35⟩, b50 := ⟨true, 34⟩, La12 := ⟨false, 241963471732⟩,
    u9 := ⟨true, 449954596⟩, v9 := ⟨true, 672514457⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 272⟩), (⟨true, 272⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 34⟩, b50 := ⟨true, 33⟩, La12 := ⟨false, 248252098992⟩,
    u9 := ⟨true, 443945083⟩, v9 := ⟨true, 678313867⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 264⟩), (⟨true, 264⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 33⟩, b50 := ⟨true, 32⟩, La12 := ⟨false, 254626819832⟩,
    u9 := ⟨true, 437936988⟩, v9 := ⟨true, 683495999⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 256⟩), (⟨true, 256⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 32⟩, b50 := ⟨true, 31⟩, La12 := ⟨false, 261086231966⟩,
    u9 := ⟨true, 431928870⟩, v9 := ⟨true, 688141043⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 248⟩), (⟨true, 248⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 750⟩), (⟨false, 750⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 31⟩, b50 := ⟨true, 30⟩, La12 := ⟨false, 267628845622⟩,
    u9 := ⟨true, 427952170⟩, v9 := ⟨true, 689674078⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 240⟩), (⟨true, 240⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 30⟩, b50 := ⟨true, 29⟩, La12 := ⟨false, 274253084335⟩,
    u9 := ⟨true, 421955598⟩, v9 := ⟨true, 693558597⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 232⟩), (⟨true, 232⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 29⟩, b50 := ⟨true, 28⟩, La12 := ⟨false, 280957285847⟩,
    u9 := ⟨true, 417189102⟩, v9 := ⟨true, 693965878⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2112⟩), (⟨true, 2112⟩, ⟨true, 1168⟩), (⟨true, 1168⟩, ⟨true, 224⟩), (⟨true, 224⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 28⟩, b50 := ⟨true, 27⟩, La12 := ⟨false, 287739703154⟩,
    u9 := ⟨true, 413176128⟩, v9 := ⟨true, 694821636⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2108⟩), (⟨true, 2108⟩, ⟨true, 1162⟩), (⟨true, 1162⟩, ⟨true, 689⟩), (⟨true, 689⟩, ⟨true, 216⟩), (⟨true, 216⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 27⟩, b50 := ⟨true, 26⟩, La12 := ⟨false, 294598505679⟩,
    u9 := ⟨true, 408647297⟩, v9 := ⟨true, 697146792⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2104⟩), (⟨true, 2104⟩, ⟨true, 1156⟩), (⟨true, 1156⟩, ⟨true, 682⟩), (⟨true, 682⟩, ⟨true, 208⟩), (⟨true, 208⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 26⟩, b50 := ⟨true, 25⟩, La12 := ⟨false, 301531780580⟩,
    u9 := ⟨true, 405637662⟩, v9 := ⟨true, 698707692⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2100⟩), (⟨true, 2100⟩, ⟨true, 1150⟩), (⟨true, 1150⟩, ⟨true, 675⟩), (⟨true, 675⟩, ⟨true, 200⟩), (⟨true, 200⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 25⟩, b50 := ⟨true, 24⟩, La12 := ⟨false, 308537534194⟩,
    u9 := ⟨true, 400979283⟩, v9 := ⟨true, 700982019⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2096⟩), (⟨true, 2096⟩, ⟨true, 1144⟩), (⟨true, 1144⟩, ⟨true, 668⟩), (⟨true, 668⟩, ⟨true, 192⟩), (⟨true, 192⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 24⟩, b50 := ⟨true, 23⟩, La12 := ⟨false, 315613693619⟩,
    u9 := ⟨true, 398514830⟩, v9 := ⟨true, 703178922⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2092⟩), (⟨true, 2092⟩, ⟨true, 1138⟩), (⟨true, 1138⟩, ⟨true, 661⟩), (⟨true, 661⟩, ⟨true, 184⟩), (⟨true, 184⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 23⟩, b50 := ⟨true, 22⟩, La12 := ⟨false, 322758108434⟩,
    u9 := ⟨true, 394244211⟩, v9 := ⟨true, 703836446⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2088⟩), (⟨true, 2088⟩, ⟨true, 1132⟩), (⟨true, 1132⟩, ⟨true, 654⟩), (⟨true, 654⟩, ⟨true, 176⟩), (⟨true, 176⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 22⟩, b50 := ⟨true, 21⟩, La12 := ⟨false, 329968552545⟩,
    u9 := ⟨true, 391734914⟩, v9 := ⟨true, 703891107⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2084⟩), (⟨true, 2084⟩, ⟨true, 1126⟩), (⟨true, 1126⟩, ⟨true, 647⟩), (⟨true, 647⟩, ⟨true, 168⟩), (⟨true, 168⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 21⟩, b50 := ⟨true, 20⟩, La12 := ⟨false, 337242726178⟩,
    u9 := ⟨true, 386950561⟩, v9 := ⟨true, 708511386⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2080⟩), (⟨true, 2080⟩, ⟨true, 1120⟩), (⟨true, 1120⟩, ⟨true, 640⟩), (⟨true, 640⟩, ⟨true, 160⟩), (⟨true, 160⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 20⟩, b50 := ⟨true, 19⟩, La12 := ⟨false, 344578257997⟩,
    u9 := ⟨true, 384425451⟩, v9 := ⟨true, 708641865⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2076⟩), (⟨true, 2076⟩, ⟨true, 1114⟩), (⟨true, 1114⟩, ⟨true, 633⟩), (⟨true, 633⟩, ⟨true, 152⟩), (⟨true, 152⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 19⟩, b50 := ⟨true, 18⟩, La12 := ⟨false, 351972707352⟩,
    u9 := ⟨true, 379422146⟩, v9 := ⟨true, 710911649⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2072⟩), (⟨true, 2072⟩, ⟨true, 1108⟩), (⟨true, 1108⟩, ⟨true, 626⟩), (⟨true, 626⟩, ⟨true, 144⟩), (⟨true, 144⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 18⟩, b50 := ⟨true, 17⟩, La12 := ⟨false, 359423566658⟩,
    u9 := ⟨true, 377962529⟩, v9 := ⟨true, 710207079⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2068⟩), (⟨true, 2068⟩, ⟨true, 1102⟩), (⟨true, 1102⟩, ⟨true, 619⟩), (⟨true, 619⟩, ⟨true, 136⟩), (⟨true, 136⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 17⟩, b50 := ⟨true, 16⟩, La12 := ⟨false, 366928263898⟩,
    u9 := ⟨true, 372434745⟩, v9 := ⟨true, 714215710⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2064⟩), (⟨true, 2064⟩, ⟨true, 1096⟩), (⟨true, 1096⟩, ⟨true, 612⟩), (⟨true, 612⟩, ⟨true, 128⟩), (⟨true, 128⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 16⟩, b50 := ⟨true, 15⟩, La12 := ⟨false, 374484165242⟩,
    u9 := ⟨true, 369881133⟩, v9 := ⟨true, 714444032⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2060⟩), (⟨true, 2060⟩, ⟨true, 1090⟩), (⟨true, 1090⟩, ⟨true, 605⟩), (⟨true, 605⟩, ⟨true, 120⟩), (⟨true, 120⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 15⟩, b50 := ⟨true, 14⟩, La12 := ⟨false, 382088577794⟩,
    u9 := ⟨true, 365382315⟩, v9 := ⟨true, 717718910⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2056⟩), (⟨true, 2056⟩, ⟨true, 1084⟩), (⟨true, 1084⟩, ⟨true, 598⟩), (⟨true, 598⟩, ⟨true, 112⟩), (⟨true, 112⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 14⟩, b50 := ⟨true, 13⟩, La12 := ⟨false, 389738752436⟩,
    u9 := ⟨true, 363203993⟩, v9 := ⟨true, 716244424⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2052⟩), (⟨true, 2052⟩, ⟨true, 1078⟩), (⟨true, 1078⟩, ⟨true, 591⟩), (⟨true, 591⟩, ⟨true, 104⟩), (⟨true, 104⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 13⟩, b50 := ⟨true, 12⟩, La12 := ⟨false, 397431886794⟩,
    u9 := ⟨true, 357904131⟩, v9 := ⟨true, 718550464⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2048⟩), (⟨true, 2048⟩, ⟨true, 1072⟩), (⟨true, 1072⟩, ⟨true, 584⟩), (⟨true, 584⟩, ⟨true, 96⟩), (⟨true, 96⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 12⟩, b50 := ⟨true, 11⟩, La12 := ⟨false, 405165128300⟩,
    u9 := ⟨true, 353297163⟩, v9 := ⟨true, 721960914⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2044⟩), (⟨true, 2044⟩, ⟨true, 1066⟩), (⟨true, 1066⟩, ⟨true, 577⟩), (⟨true, 577⟩, ⟨true, 88⟩), (⟨true, 88⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 11⟩, b50 := ⟨true, 10⟩, La12 := ⟨false, 412935577351⟩,
    u9 := ⟨true, 351038889⟩, v9 := ⟨true, 720531050⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2040⟩), (⟨true, 2040⟩, ⟨true, 1060⟩), (⟨true, 1060⟩, ⟨true, 570⟩), (⟨true, 570⟩, ⟨true, 80⟩), (⟨true, 80⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] }
]

theorem n1DualChunk2_verified :
    checkN1DualCellCover ⟨true, 40⟩ ⟨true, 10⟩ n1DualChunk2 = true := by
  prawitz_kernel_rfl

def n1DualChunk3 : List N1DualCell := [
  { a50 := ⟨true, 10⟩, b50 := ⟨true, 9⟩, La12 := ⟨false, 420740290560⟩,
    u9 := ⟨true, 345585082⟩, v9 := ⟨true, 722852211⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2036⟩), (⟨true, 2036⟩, ⟨true, 1054⟩), (⟨true, 1054⟩, ⟨true, 563⟩), (⟨true, 563⟩, ⟨true, 72⟩), (⟨true, 72⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 9⟩, b50 := ⟨true, 8⟩, La12 := ⟨false, 428576284098⟩,
    u9 := ⟨true, 340889260⟩, v9 := ⟨true, 726409644⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2032⟩), (⟨true, 2032⟩, ⟨true, 1048⟩), (⟨true, 1048⟩, ⟨true, 556⟩), (⟨true, 556⟩, ⟨true, 64⟩), (⟨true, 64⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 8⟩, b50 := ⟨true, 7⟩, La12 := ⟨false, 436440537108⟩,
    u9 := ⟨true, 335554877⟩, v9 := ⟨true, 726878377⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2028⟩), (⟨true, 2028⟩, ⟨true, 1042⟩), (⟨true, 1042⟩, ⟨true, 549⟩), (⟨true, 549⟩, ⟨true, 56⟩), (⟨true, 56⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 7⟩, b50 := ⟨true, 6⟩, La12 := ⟨false, 444329995194⟩,
    u9 := ⟨true, 332978426⟩, v9 := ⟨true, 727389480⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2024⟩), (⟨true, 2024⟩, ⟨true, 1036⟩), (⟨true, 1036⟩, ⟨true, 542⟩), (⟨true, 542⟩, ⟨true, 48⟩), (⟨true, 48⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 6⟩, b50 := ⟨true, 5⟩, La12 := ⟨false, 452241573979⟩,
    u9 := ⟨true, 328213815⟩, v9 := ⟨true, 731104592⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2020⟩), (⟨true, 2020⟩, ⟨true, 1030⟩), (⟨true, 1030⟩, ⟨true, 535⟩), (⟨true, 535⟩, ⟨true, 40⟩), (⟨true, 40⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 5⟩, b50 := ⟨true, 4⟩, La12 := ⟨false, 460172162722⟩,
    u9 := ⟨true, 322698014⟩, v9 := ⟨true, 731571489⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2016⟩), (⟨true, 2016⟩, ⟨true, 1024⟩), (⟨true, 1024⟩, ⟨true, 528⟩), (⟨true, 528⟩, ⟨true, 32⟩), (⟨true, 32⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 4⟩, b50 := ⟨true, 3⟩, La12 := ⟨false, 468118627985⟩,
    u9 := ⟨true, 316961904⟩, v9 := ⟨true, 733917546⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2012⟩), (⟨true, 2012⟩, ⟨true, 1018⟩), (⟨true, 1018⟩, ⟨true, 521⟩), (⟨true, 521⟩, ⟨true, 24⟩), (⟨true, 24⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 3⟩, b50 := ⟨true, 2⟩, La12 := ⟨false, 476077817345⟩,
    u9 := ⟨true, 312102231⟩, v9 := ⟨true, 737775039⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2008⟩), (⟨true, 2008⟩, ⟨true, 1012⟩), (⟨true, 1012⟩, ⟨true, 514⟩), (⟨true, 514⟩, ⟨true, 16⟩), (⟨true, 16⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 2⟩, b50 := ⟨true, 1⟩, La12 := ⟨false, 484046563147⟩,
    u9 := ⟨true, 306378112⟩, v9 := ⟨true, 738206397⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2004⟩), (⟨true, 2004⟩, ⟨true, 1006⟩), (⟨true, 1006⟩, ⟨true, 507⟩), (⟨true, 507⟩, ⟨true, 8⟩), (⟨true, 8⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨true, 1⟩, b50 := ⟨false, 0⟩, La12 := ⟨false, 492021686283⟩,
    u9 := ⟨true, 301483279⟩, v9 := ⟨true, 742172015⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 500⟩), (⟨false, 500⟩, ⟨false, 1000⟩), (⟨false, 1000⟩, ⟨false, 2000⟩), (⟨false, 2000⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 0⟩, b50 := ⟨false, 1⟩, La12 := ⟨false, 500000000000⟩,
    u9 := ⟨true, 295595375⟩, v9 := ⟨true, 744571848⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 8⟩), (⟨false, 8⟩, ⟨false, 507⟩), (⟨false, 507⟩, ⟨false, 1006⟩), (⟨false, 1006⟩, ⟨false, 2004⟩), (⟨false, 2004⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 1⟩, b50 := ⟨false, 2⟩, La12 := ⟨false, 507978313716⟩,
    u9 := ⟨true, 289694803⟩, v9 := ⟨true, 744981159⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 16⟩), (⟨false, 16⟩, ⟨false, 514⟩), (⟨false, 514⟩, ⟨false, 1012⟩), (⟨false, 1012⟩, ⟨false, 2008⟩), (⟨false, 2008⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 2⟩, b50 := ⟨false, 3⟩, La12 := ⟨false, 515953436852⟩,
    u9 := ⟨true, 284711126⟩, v9 := ⟨true, 747102280⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 24⟩), (⟨false, 24⟩, ⟨false, 521⟩), (⟨false, 521⟩, ⟨false, 1018⟩), (⟨false, 1018⟩, ⟨false, 2012⟩), (⟨false, 2012⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 3⟩, b50 := ⟨false, 4⟩, La12 := ⟨false, 523922182654⟩,
    u9 := ⟨true, 278644406⟩, v9 := ⟨true, 747486302⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 32⟩), (⟨false, 32⟩, ⟨false, 528⟩), (⟨false, 528⟩, ⟨false, 1024⟩), (⟨false, 1024⟩, ⟨false, 2016⟩), (⟨false, 2016⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 4⟩, b50 := ⟨false, 5⟩, La12 := ⟨false, 531881372013⟩,
    u9 := ⟨true, 273668765⟩, v9 := ⟨true, 751714941⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 40⟩), (⟨false, 40⟩, ⟨false, 535⟩), (⟨false, 535⟩, ⟨false, 1030⟩), (⟨false, 1030⟩, ⟨false, 2020⟩), (⟨false, 2020⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 5⟩, b50 := ⟨false, 6⟩, La12 := ⟨false, 539827837276⟩,
    u9 := ⟨true, 267625673⟩, v9 := ⟨true, 754155649⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 48⟩), (⟨false, 48⟩, ⟨false, 542⟩), (⟨false, 542⟩, ⟨false, 1036⟩), (⟨false, 1036⟩, ⟨false, 2024⟩), (⟨false, 2024⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 6⟩, b50 := ⟨false, 7⟩, La12 := ⟨false, 547758426019⟩,
    u9 := ⟨true, 261440109⟩, v9 := ⟨true, 754532124⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 56⟩), (⟨false, 56⟩, ⟨false, 549⟩), (⟨false, 549⟩, ⟨false, 1042⟩), (⟨false, 1042⟩, ⟨false, 2028⟩), (⟨false, 2028⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 7⟩, b50 := ⟨false, 8⟩, La12 := ⟨false, 555670004803⟩,
    u9 := ⟨true, 251516229⟩, v9 := ⟨true, 756096893⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 64⟩), (⟨false, 64⟩, ⟨false, 556⟩), (⟨false, 556⟩, ⟨false, 1048⟩), (⟨false, 1048⟩, ⟨false, 2032⟩), (⟨false, 2032⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 8⟩, b50 := ⟨false, 9⟩, La12 := ⟨false, 563559462883⟩,
    u9 := ⟨true, 245148691⟩, v9 := ⟨true, 756360795⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 72⟩), (⟨false, 72⟩, ⟨false, 563⟩), (⟨false, 563⟩, ⟨false, 1054⟩), (⟨false, 1054⟩, ⟨false, 2036⟩), (⟨false, 2036⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 9⟩, b50 := ⟨false, 10⟩, La12 := ⟨false, 571423715877⟩,
    u9 := ⟨true, 240111785⟩, v9 := ⟨true, 760792364⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 80⟩), (⟨false, 80⟩, ⟨false, 570⟩), (⟨false, 570⟩, ⟨false, 1060⟩), (⟨false, 1060⟩, ⟨false, 2040⟩), (⟨false, 2040⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 10⟩, b50 := ⟨false, 11⟩, La12 := ⟨false, 579259709380⟩,
    u9 := ⟨true, 229916874⟩, v9 := ⟨true, 762094039⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 88⟩), (⟨false, 88⟩, ⟨false, 577⟩), (⟨false, 577⟩, ⟨false, 1066⟩), (⟨false, 1066⟩, ⟨false, 2044⟩), (⟨false, 2044⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 11⟩, b50 := ⟨false, 12⟩, La12 := ⟨false, 587064422509⟩,
    u9 := ⟨true, 223396538⟩, v9 := ⟨true, 762291789⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 96⟩), (⟨false, 96⟩, ⟨false, 584⟩), (⟨false, 584⟩, ⟨false, 1072⟩), (⟨false, 1072⟩, ⟨false, 2048⟩), (⟨false, 2048⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 12⟩, b50 := ⟨false, 13⟩, La12 := ⟨false, 594834871394⟩,
    u9 := ⟨true, 216818474⟩, v9 := ⟨true, 762466994⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 104⟩), (⟨false, 104⟩, ⟨false, 591⟩), (⟨false, 591⟩, ⟨false, 1078⟩), (⟨false, 1078⟩, ⟨false, 2052⟩), (⟨false, 2052⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 13⟩, b50 := ⟨false, 14⟩, La12 := ⟨false, 602568112578⟩,
    u9 := ⟨true, 205794276⟩, v9 := ⟨true, 763341141⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 112⟩), (⟨false, 112⟩, ⟨false, 598⟩), (⟨false, 598⟩, ⟨false, 1084⟩), (⟨false, 1084⟩, ⟨false, 2056⟩), (⟨false, 2056⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 14⟩, b50 := ⟨false, 15⟩, La12 := ⟨false, 610261246342⟩,
    u9 := ⟨true, 198597630⟩, v9 := ⟨true, 761179318⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 120⟩), (⟨false, 120⟩, ⟨false, 605⟩), (⟨false, 605⟩, ⟨false, 1090⟩), (⟨false, 1090⟩, ⟨false, 2060⟩), (⟨false, 2060⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 15⟩, b50 := ⟨false, 16⟩, La12 := ⟨false, 617911419933⟩,
    u9 := ⟨true, 192470581⟩, v9 := ⟨true, 763433966⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 128⟩), (⟨false, 128⟩, ⟨false, 612⟩), (⟨false, 612⟩, ⟨false, 1096⟩), (⟨false, 1096⟩, ⟨false, 2064⟩), (⟨false, 2064⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 16⟩, b50 := ⟨false, 17⟩, La12 := ⟨false, 625515830695⟩,
    u9 := ⟨true, 181863563⟩, v9 := ⟨true, 763991615⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 136⟩), (⟨false, 136⟩, ⟨false, 619⟩), (⟨false, 619⟩, ⟨false, 1102⟩), (⟨false, 1102⟩, ⟨false, 2068⟩), (⟨false, 2068⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 17⟩, b50 := ⟨false, 18⟩, La12 := ⟨false, 633071729092⟩,
    u9 := ⟨true, 174100382⟩, v9 := ⟨true, 761503179⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 144⟩), (⟨false, 144⟩, ⟨false, 626⟩), (⟨false, 626⟩, ⟨false, 1108⟩), (⟨false, 1108⟩, ⟨false, 2072⟩), (⟨false, 2072⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 18⟩, b50 := ⟨false, 19⟩, La12 := ⟨false, 640576421617⟩,
    u9 := ⟨true, 163396400⟩, v9 := ⟨true, 761712637⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 152⟩), (⟨false, 152⟩, ⟨false, 633⟩), (⟨false, 633⟩, ⟨false, 1114⟩), (⟨false, 1114⟩, ⟨false, 2076⟩), (⟨false, 2076⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 19⟩, b50 := ⟨false, 20⟩, La12 := ⟨false, 648027273575⟩,
    u9 := ⟨true, 156437014⟩, v9 := ⟨true, 761352600⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 160⟩), (⟨false, 160⟩, ⟨false, 640⟩), (⟨false, 640⟩, ⟨false, 1120⟩), (⟨false, 1120⟩, ⟨false, 2080⟩), (⟨false, 2080⟩, ⟨false, 4000⟩)] }
]

theorem n1DualChunk3_verified :
    checkN1DualCellCover ⟨true, 10⟩ ⟨false, 20⟩ n1DualChunk3 = true := by
  prawitz_kernel_rfl

def n1DualChunk4 : List N1DualCell := [
  { a50 := ⟨false, 20⟩, b50 := ⟨false, 21⟩, La12 := ⟨false, 655421711741⟩,
    u9 := ⟨true, 143969060⟩, v9 := ⟨true, 756334367⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 168⟩), (⟨false, 168⟩, ⟨false, 647⟩), (⟨false, 647⟩, ⟨false, 1126⟩), (⟨false, 1126⟩, ⟨false, 2084⟩), (⟨false, 2084⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 21⟩, b50 := ⟨false, 22⟩, La12 := ⟨false, 662757226876⟩,
    u9 := ⟨true, 137178332⟩, v9 := ⟨true, 755809186⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 176⟩), (⟨false, 176⟩, ⟨false, 654⟩), (⟨false, 654⟩, ⟨false, 1132⟩), (⟨false, 1132⟩, ⟨false, 2088⟩), (⟨false, 2088⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 22⟩, b50 := ⟨false, 23⟩, La12 := ⟨false, 670031376101⟩,
    u9 := ⟨true, 125703012⟩, v9 := ⟨true, 752724925⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 184⟩), (⟨false, 184⟩, ⟨false, 661⟩), (⟨false, 661⟩, ⟨false, 1138⟩), (⟨false, 1138⟩, ⟨false, 2092⟩), (⟨false, 2092⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 23⟩, b50 := ⟨false, 24⟩, La12 := ⟨false, 677241785112⟩,
    u9 := ⟨true, 118109572⟩, v9 := ⟨true, 749601857⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 192⟩), (⟨false, 192⟩, ⟨false, 1144⟩), (⟨false, 1144⟩, ⟨false, 2096⟩), (⟨false, 2096⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 24⟩, b50 := ⟨false, 25⟩, La12 := ⟨false, 684386150242⟩,
    u9 := ⟨true, 106774694⟩, v9 := ⟨true, 746068426⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 200⟩), (⟨false, 200⟩, ⟨false, 1150⟩), (⟨false, 1150⟩, ⟨false, 2100⟩), (⟨false, 2100⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 25⟩, b50 := ⟨false, 26⟩, La12 := ⟨false, 691462240347⟩,
    u9 := ⟨true, 99301072⟩, v9 := ⟨true, 742752335⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 208⟩), (⟨false, 208⟩, ⟨false, 1156⟩), (⟨false, 1156⟩, ⟨false, 2104⟩), (⟨false, 2104⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 26⟩, b50 := ⟨false, 27⟩, La12 := ⟨false, 698467898521⟩,
    u9 := ⟨true, 87556311⟩, v9 := ⟨true, 736095084⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 216⟩), (⟨false, 216⟩, ⟨false, 1162⟩), (⟨false, 1162⟩, ⟨false, 2108⟩), (⟨false, 2108⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 27⟩, b50 := ⟨false, 28⟩, La12 := ⟨false, 705401043627⟩,
    u9 := ⟨true, 78509017⟩, v9 := ⟨true, 727295608⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 224⟩), (⟨false, 224⟩, ⟨false, 1168⟩), (⟨false, 1168⟩, ⟨false, 2112⟩), (⟨false, 2112⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 28⟩, b50 := ⟨false, 29⟩, La12 := ⟨false, 712259671630⟩,
    u9 := ⟨true, 66991595⟩, v9 := ⟨true, 712637226⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 232⟩), (⟨false, 232⟩, ⟨false, 1174⟩), (⟨false, 1174⟩, ⟨false, 2116⟩), (⟨false, 2116⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 29⟩, b50 := ⟨false, 30⟩, La12 := ⟨false, 719041856742⟩,
    u9 := ⟨true, 54808270⟩, v9 := ⟨true, 697979671⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 240⟩), (⟨false, 240⟩, ⟨false, 1180⟩), (⟨false, 1180⟩, ⟨false, 2120⟩), (⟨false, 2120⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 30⟩, b50 := ⟨false, 31⟩, La12 := ⟨false, 725745752348⟩,
    u9 := ⟨true, 48818486⟩, v9 := ⟨true, 685338034⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 248⟩), (⟨false, 248⟩, ⟨false, 2124⟩), (⟨false, 2124⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 31⟩, b50 := ⟨false, 32⟩, La12 := ⟨false, 732369591727⟩,
    u9 := ⟨true, 38250692⟩, v9 := ⟨true, 671068834⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 256⟩), (⟨false, 256⟩, ⟨false, 2128⟩), (⟨false, 2128⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 32⟩, b50 := ⟨false, 33⟩, La12 := ⟨false, 738911688546⟩,
    u9 := ⟨true, 32449376⟩, v9 := ⟨true, 656758930⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 264⟩), (⟨false, 264⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 33⟩, b50 := ⟨false, 34⟩, La12 := ⟨false, 745370437128⟩,
    u9 := ⟨true, 24640885⟩, v9 := ⟨true, 645634838⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 272⟩), (⟨false, 272⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 34⟩, b50 := ⟨false, 35⟩, La12 := ⟨false, 751744312477⟩,
    u9 := ⟨true, 20124273⟩, v9 := ⟨true, 632274077⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 280⟩), (⟨false, 280⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 35⟩, b50 := ⟨false, 36⟩, La12 := ⟨false, 758031870060⟩,
    u9 := ⟨true, 13570723⟩, v9 := ⟨true, 621567883⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 288⟩), (⟨false, 288⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 36⟩, b50 := ⟨false, 37⟩, La12 := ⟨false, 764231745342⟩,
    u9 := ⟨true, 7639923⟩, v9 := ⟨true, 610929150⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 296⟩), (⟨false, 296⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 37⟩, b50 := ⟨false, 38⟩, La12 := ⟨false, 770342653052⟩,
    u9 := ⟨true, 3424704⟩, v9 := ⟨true, 599601365⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 304⟩), (⟨false, 304⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 38⟩, b50 := ⟨false, 39⟩, La12 := ⟨false, 776363386185⟩,
    u9 := ⟨false, 156533⟩, v9 := ⟨true, 588539862⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 312⟩), (⟨false, 312⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 39⟩, b50 := ⟨false, 40⟩, La12 := ⟨false, 782292814731⟩,
    u9 := ⟨false, 5821434⟩, v9 := ⟨true, 575513748⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 320⟩), (⟨false, 320⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 40⟩, b50 := ⟨false, 41⟩, La12 := ⟨false, 788129884113⟩,
    u9 := ⟨false, 7518924⟩, v9 := ⟨true, 567834138⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 328⟩), (⟨false, 328⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 41⟩, b50 := ⟨false, 42⟩, La12 := ⟨false, 793873613341⟩,
    u9 := ⟨false, 11000021⟩, v9 := ⟨true, 558000243⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 336⟩), (⟨false, 336⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 42⟩, b50 := ⟨false, 43⟩, La12 := ⟨false, 799523092864⟩,
    u9 := ⟨false, 15301019⟩, v9 := ⟨true, 545332090⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 344⟩), (⟨false, 344⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 43⟩, b50 := ⟨false, 44⟩, La12 := ⟨false, 805077482119⟩,
    u9 := ⟨false, 16053280⟩, v9 := ⟨true, 538331919⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 352⟩), (⟨false, 352⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 44⟩, b50 := ⟨false, 45⟩, La12 := ⟨false, 810536006759⟩,
    u9 := ⟨false, 19594461⟩, v9 := ⟨true, 525952611⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 360⟩), (⟨false, 360⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 45⟩, b50 := ⟨false, 46⟩, La12 := ⟨false, 815897955566⟩,
    u9 := ⟨false, 19812082⟩, v9 := ⟨true, 519418461⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 368⟩), (⟨false, 368⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 46⟩, b50 := ⟨false, 47⟩, La12 := ⟨false, 821162677031⟩,
    u9 := ⟨false, 21367286⟩, v9 := ⟨true, 510310203⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 376⟩), (⟨false, 376⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 47⟩, b50 := ⟨false, 48⟩, La12 := ⟨false, 826329575602⟩,
    u9 := ⟨false, 23791734⟩, v9 := ⟨true, 498333139⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 384⟩), (⟨false, 384⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 48⟩, b50 := ⟨false, 49⟩, La12 := ⟨false, 831398107576⟩,
    u9 := ⟨false, 22105651⟩, v9 := ⟨true, 495441824⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 392⟩), (⟨false, 392⟩, ⟨false, 4000⟩)] },
  { a50 := ⟨false, 49⟩, b50 := ⟨false, 50⟩, La12 := ⟨false, 836367776656⟩,
    u9 := ⟨false, 26315500⟩, v9 := ⟨true, 477716932⟩,
    negIntervals := [(⟨true, 4000⟩, ⟨true, 2000⟩), (⟨true, 2000⟩, ⟨true, 1000⟩), (⟨true, 1000⟩, ⟨true, 500⟩), (⟨true, 500⟩, ⟨false, 0⟩)],
    posIntervals := [(⟨false, 0⟩, ⟨false, 400⟩), (⟨false, 400⟩, ⟨false, 4000⟩)] }
]

theorem n1DualChunk4_verified :
    checkN1DualCellCover ⟨false, 20⟩ ⟨false, 50⟩ n1DualChunk4 = true := by
  prawitz_kernel_rfl

noncomputable section

/-! ## Soundness of the `SInt` dual checker -/

@[simp] private theorem smulI_toInt (a b : SInt) :
    (smulI a b).toInt = a.toInt * b.toInt := SInt.toInt_mulUnscaled a b

@[simp] private theorem saddI_toInt (a b : SInt) :
    (saddI a b).toInt = a.toInt + b.toInt := SInt.toInt_add a b

@[simp] private theorem ssubI_toInt (a b : SInt) :
    (ssubI a b).toInt = a.toInt - b.toInt := SInt.toInt_sub a b

@[simp] private theorem snatI_toInt (n : Nat) :
    (snatI n).toInt = (n : ℤ) := rfl

private theorem gaussHalfInt4SInt_coe (z : SInt) :
    ((gaussHalfInt4SInt z).toInt : ℝ) =
      262500000000000 * gaussHalfIntPoly 4 ((z.toInt : ℝ) / 50) := by
  unfold gaussHalfInt4SInt gaussHalfIntPoly
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

private theorem gaussHalfInt5SInt_coe (z : SInt) :
    ((gaussHalfInt5SInt z).toInt : ℝ) =
      47250000000000000000 * gaussHalfIntPoly 5 ((z.toInt : ℝ) / 50) := by
  unfold gaussHalfInt5SInt gaussHalfIntPoly
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Soundness of `checkGaussianLower2SInt`:
`(La12.toInt : ℝ) / 10^12 ≤ gaussianCDF ((a50.toInt : ℝ) / 50)`. -/
theorem checkGaussianLower2SInt_sound {a50 La12 : SInt}
    (h : checkGaussianLower2SInt a50 La12 = true) :
    (La12.toInt : ℝ) / 1000000000000 ≤ gaussianCDF ((a50.toInt : ℝ) / 50) := by
  unfold checkGaussianLower2SInt at h
  cases hcond : SInt.ble SInt.zero a50
  · rw [hcond] at h
    simp only [Bool.false_eq_true, ↓reduceIte, SInt.ble_iff_toInt_le, smulI_toInt,
      ssubI_toInt, snatI_toInt] at h
    have ha' : a50.toInt < 0 := by
      simpa using SInt.ble_eq_false_iff_toInt_lt SInt.zero a50 |>.mp hcond
    have haq : ¬(0 : ℚ) ≤ (a50.toInt : ℚ) / 50 := by
      have haR : (a50.toInt : ℚ) < 0 := by exact_mod_cast ha'
      linarith
    have hcdf := gaussianCDFRatLower_le 2 ((a50.toInt : ℚ) / 50)
    unfold gaussianCDFRatLower at hcdf
    simp only [haq, ite_false] at hcdf
    push_cast at hcdf
    have hpoly_eq :
        (gaussHalfIntRat 5 (-((a50.toInt : ℚ) / 50)) : ℝ) =
          gaussHalfIntPoly 5 (-(a50.toInt : ℝ) / 50) := by
      have hc := gaussHalfIntRat_coe 5 (-((a50.toInt : ℚ) / 50))
      push_cast at hc ⊢
      simpa [neg_div] using hc
    have hineqR :
        (94500000000000000000 : ℝ) * (La12.toInt : ℝ) ≤
          47250000000000000000000000000000 -
            797884560804 * ((gaussHalfInt5SInt (SInt.negate a50)).toInt : ℝ) := by
      exact_mod_cast h
    rw [gaussHalfInt5SInt_coe, SInt.toInt_negate] at hineqR
    push_cast at hineqR
    unfold phi0RatHi at hcdf
    push_cast at hcdf
    linarith
  · rw [hcond] at h
    simp only [↓reduceIte, Bool.and_eq_true, SInt.ble_iff_toInt_le, SInt.toInt_zero,
      smulI_toInt, saddI_toInt, snatI_toInt] at h
    rcases h with ⟨hg_nn, hineq⟩
    have ha : 0 ≤ a50.toInt := by
      simpa using (SInt.ble_iff_toInt_le SInt.zero a50).mp hcond
    have haq : (0 : ℚ) ≤ (a50.toInt : ℚ) / 50 := by
      have haR : (0 : ℚ) ≤ (a50.toInt : ℚ) := by exact_mod_cast ha
      positivity
    have hcdf := gaussianCDFRatLower_le 2 ((a50.toInt : ℚ) / 50)
    unfold gaussianCDFRatLower at hcdf
    simp only [haq, ite_true] at hcdf
    have hgR : (0 : ℝ) ≤ gaussHalfIntPoly 4 ((a50.toInt : ℝ) / 50) := by
      have hgR' : (0 : ℝ) ≤ ((gaussHalfInt4SInt a50).toInt : ℝ) := by exact_mod_cast hg_nn
      rw [gaussHalfInt4SInt_coe] at hgR'
      linarith
    have hgQ : (0 : ℚ) ≤ gaussHalfIntRat (2 * 2) ((a50.toInt : ℚ) / 50) := by
      have hcoe := gaussHalfIntRat_coe 4 ((a50.toInt : ℚ) / 50)
      push_cast at hcoe
      have h1 : (0 : ℝ) ≤ (gaussHalfIntRat 4 ((a50.toInt : ℚ) / 50) : ℝ) := by linarith
      exact_mod_cast h1
    rw [max_eq_right hgQ] at hcdf
    push_cast at hcdf
    have hpoly_eq :
        (gaussHalfIntRat 4 ((a50.toInt : ℚ) / 50) : ℝ) =
          gaussHalfIntPoly 4 ((a50.toInt : ℝ) / 50) := by
      simpa using gaussHalfIntRat_coe 4 ((a50.toInt : ℚ) / 50)
    have hineqR :
        (525000000000000 : ℝ) * (La12.toInt : ℝ) ≤
          262500000000000000000000000 +
            797884560802 * ((gaussHalfInt4SInt a50).toInt : ℝ) := by
      exact_mod_cast hineq
    rw [gaussHalfInt4SInt_coe] at hineqR
    unfold phi0RatLo at hcdf
    push_cast at hcdf
    linarith

/-- Soundness of `checkCubicBernstein400SInt` on `[l400 / 400, r400 / 400]`. -/
theorem checkCubicBernstein400SInt_sound {c0_12 c1_12 c2_12 c3_12 l400 r400 : SInt}
    (h : checkCubicBernstein400SInt c0_12 c1_12 c2_12 c3_12 l400 r400 = true)
    {y : ℝ} (hly : (l400.toInt : ℝ) / 400 ≤ y) (hyr : y ≤ (r400.toInt : ℝ) / 400) :
    0 ≤ ((c0_12.toInt : ℝ) + (c1_12.toInt : ℝ) * y + (c2_12.toInt : ℝ) * y ^ 2 +
      (c3_12.toInt : ℝ) * y ^ 3) / 1000000000000 := by
  unfold checkCubicBernstein400SInt at h
  simp only [Bool.and_eq_true, SInt.blt_iff_toInt_lt, SInt.ble_iff_toInt_le, SInt.toInt_zero,
    saddI_toInt, ssubI_toInt, smulI_toInt, snatI_toInt] at h
  rcases h with ⟨⟨⟨⟨hlr, hb0⟩, hb1⟩, hb2⟩, hb3⟩
  have hlrR : (l400.toInt : ℝ) < (r400.toInt : ℝ) := by exact_mod_cast hlr
  have hh_pos : 0 < ((r400.toInt : ℝ) - (l400.toInt : ℝ)) := by linarith
  let L : ℝ := (l400.toInt : ℝ)
  let R : ℝ := (r400.toInt : ℝ)
  let C0 : ℝ := (c0_12.toInt : ℝ)
  let C1 : ℝ := (c1_12.toInt : ℝ)
  let C2 : ℝ := (c2_12.toInt : ℝ)
  let C3 : ℝ := (c3_12.toInt : ℝ)
  let B0 : ℝ := (C0 * 64000000 + C1 * 160000 * L) + (C2 * 400 * (L * L) + C3 * (L * L * L))
  let d1h : ℝ := ((C1 * 160000 + C2 * 800 * L) + C3 * 3 * (L * L)) * (R - L)
  let d2h2 : ℝ := (C2 * 400 + C3 * 3 * L) * ((R - L) * (R - L))
  let d3h3 : ℝ := C3 * ((R - L) * (R - L) * (R - L))
  have hB0 : 0 ≤ B0 := by dsimp [B0, L, C0, C1, C2, C3]; exact_mod_cast hb0
  have hB1 : 0 ≤ 3 * B0 + d1h := by dsimp [B0, d1h, L, R, C0, C1, C2, C3]; exact_mod_cast hb1
  have hB2 : 0 ≤ (3 * B0 + 2 * d1h) + d2h2 := by
    dsimp [B0, d1h, d2h2, L, R, C0, C1, C2, C3]; exact_mod_cast hb2
  have hB3 : 0 ≤ (B0 + d1h) + (d2h2 + d3h3) := by
    dsimp [B0, d1h, d2h2, d3h3, L, R, C0, C1, C2, C3]; exact_mod_cast hb3
  have hα : 0 ≤ R - 400 * y := by dsimp [R]; linarith
  have hβ : 0 ≤ 400 * y - L := by dsimp [L]; linarith
  have hid :
      (R - L) ^ 3 * 64000000 * (C0 + C1 * y + C2 * y ^ 2 + C3 * y ^ 3) =
        B0 * (R - 400 * y) ^ 3 +
          (3 * B0 + d1h) * (R - 400 * y) ^ 2 * (400 * y - L) +
          ((3 * B0 + 2 * d1h) + d2h2) * (R - 400 * y) * (400 * y - L) ^ 2 +
          ((B0 + d1h) + (d2h2 + d3h3)) * (400 * y - L) ^ 3 := by
    dsimp [B0, d1h, d2h2, d3h3]
    ring
  have hrhs_nn :
      0 ≤ B0 * (R - 400 * y) ^ 3 +
        (3 * B0 + d1h) * (R - 400 * y) ^ 2 * (400 * y - L) +
        ((3 * B0 + 2 * d1h) + d2h2) * (R - 400 * y) * (400 * y - L) ^ 2 +
        ((B0 + d1h) + (d2h2 + d3h3)) * (400 * y - L) ^ 3 := by
    positivity
  have hscale_pos : 0 < (R - L) ^ 3 * 64000000 := by dsimp [R, L]; positivity
  have hnum_nn : 0 ≤ C0 + C1 * y + C2 * y ^ 2 + C3 * y ^ 3 := by nlinarith
  exact div_nonneg hnum_nn (by norm_num)

private theorem checkContiguousIntervalsSInt_cover :
    ∀ {ivs : List (SInt × SInt)} {cur target : SInt},
      checkContiguousIntervalsSInt cur target ivs = true →
      ∀ {y : ℝ}, (cur.toInt : ℝ) / 400 ≤ y → y ≤ (target.toInt : ℝ) / 400 →
        ∃ iv ∈ ivs, (iv.1.toInt : ℝ) / 400 ≤ y ∧ y ≤ (iv.2.toInt : ℝ) / 400
  | [], _, _, h, _, _, _ => by simp [checkContiguousIntervalsSInt] at h
  | [(l, r)], cur, target, h, y, hlo, hhi => by
      change (SInt.beqVal l cur && SInt.blt l r && SInt.beqVal r target) = true at h
      simp only [Bool.and_eq_true, SInt.beqVal_iff_toInt_eq, SInt.blt_iff_toInt_lt] at h
      rcases h with ⟨⟨hl, _⟩, hr⟩
      exact ⟨(l, r), List.mem_singleton_self _, by rw [hl]; exact hlo, by rw [hr]; exact hhi⟩
  | (l, r) :: next :: tail, cur, target, h, y, hlo, hhi => by
      change (SInt.beqVal l cur && SInt.blt l r &&
        checkContiguousIntervalsSInt r target (next :: tail)) = true at h
      simp only [Bool.and_eq_true, SInt.beqVal_iff_toInt_eq, SInt.blt_iff_toInt_lt] at h
      rcases h with ⟨⟨hl, _⟩, hrest⟩
      rcases le_total y ((r.toInt : ℝ) / 400) with hyr | hry
      · exact ⟨(l, r), List.mem_cons_self, by rw [hl]; exact hlo, hyr⟩
      · obtain ⟨iv, hmem, hiv1, hiv2⟩ :=
          checkContiguousIntervalsSInt_cover hrest hry hhi
        exact ⟨iv, List.mem_cons_of_mem _ hmem, hiv1, hiv2⟩

/-- Pointwise dual inequality across all `y : ℝ` for any verified cell. -/
theorem checkN1DualCell_sound {c : N1DualCell} (hc : checkN1DualCell c = true) :
    (c.La12.toInt : ℝ) / 1000000000000 ≤ gaussianCDF ((c.a50.toInt : ℝ) / 50) ∧
      ∀ y : ℝ,
        0 ≤ (c.La12.toInt : ℝ) / 1000000000000 - (c.v9.toInt : ℝ) / 1000000000 +
          ((c.u9.toInt : ℝ) / 1000000000) * y + ((c.v9.toInt : ℝ) / 1000000000) * y ^ 2 +
          (2 / 5 : ℝ) * |y| ^ 3 -
          (Set.Iic ((c.b50.toInt : ℝ) / 50)).indicator (fun _ => (1 : ℝ)) y := by
  unfold checkN1DualCell at hc
  simp only [Bool.and_eq_true, SInt.ble_iff_toInt_le, SInt.blt_iff_toInt_lt, n1ListAll_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha_lo, hab⟩, hb_hi⟩, hgauss⟩, hcov_neg⟩, hall_neg⟩, hcov_pos⟩,
    hall_pos⟩, hltail⟩, hrtail⟩, hatom⟩
  refine ⟨checkGaussianLower2SInt_sound hgauss, fun y => ?_⟩
  let b : ℝ := (c.b50.toInt : ℝ) / 50
  have ha_lo' : (-100 : ℤ) ≤ c.a50.toInt := by simpa [SInt.toInt] using ha_lo
  have hb_hi' : c.b50.toInt ≤ (50 : ℤ) := by simpa [SInt.toInt] using hb_hi
  have hb_gt : (-2 : ℝ) < b := by
    dsimp [b]
    have : (-100 : ℝ) < (c.b50.toInt : ℝ) := by exact_mod_cast (lt_of_le_of_lt ha_lo' hab)
    linarith
  have hb_le : b ≤ 1 := by
    dsimp [b]
    have : (c.b50.toInt : ℝ) ≤ 50 := by exact_mod_cast hb_hi'
    linarith
  by_cases hyb : y = b
  · subst hyb
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl)]
    unfold checkClosedAtomAtBSInt at hatom
    cases hb0 : SInt.ble SInt.zero c.b50
    · rw [hb0] at hatom
      simp only [Bool.false_eq_true, ↓reduceIte, SInt.ble_iff_toInt_le, SInt.toInt_zero,
        saddI_toInt, ssubI_toInt, smulI_toInt, snatI_toInt] at hatom
      have hb_neg : c.b50.toInt < 0 := by
        simpa using (SInt.ble_eq_false_iff_toInt_lt SInt.zero c.b50).mp hb0
      have hbR : (c.b50.toInt : ℝ) / 50 ≤ 0 := by
        have : (c.b50.toInt : ℝ) < 0 := by exact_mod_cast hb_neg
        linarith
      rw [abs_of_nonpos hbR]
      have hc3 : (⟨true, 400000000000⟩ : SInt).toInt = -400000000000 := rfl
      rw [hc3] at hatom
      have hatomR :
          (0 : ℝ) ≤ (((c.La12.toInt : ℝ) - 1000 * (c.v9.toInt : ℝ) - 1000000000000) * 125000 +
            2500000 * (c.u9.toInt : ℝ) * (c.b50.toInt : ℝ)) +
            (50000 * (c.v9.toInt : ℝ) * ((c.b50.toInt : ℝ) * (c.b50.toInt : ℝ)) +
            (-400000000000 : ℝ) * ((c.b50.toInt : ℝ) * (c.b50.toInt : ℝ) * (c.b50.toInt : ℝ))) := by
        exact_mod_cast hatom
      dsimp [b]
      nlinarith
    · rw [hb0] at hatom
      simp only [↓reduceIte, SInt.ble_iff_toInt_le, SInt.toInt_zero,
        saddI_toInt, ssubI_toInt, smulI_toInt, snatI_toInt] at hatom
      have hb_nn : 0 ≤ c.b50.toInt := by
        simpa using (SInt.ble_iff_toInt_le SInt.zero c.b50).mp hb0
      have hbR : (0 : ℝ) ≤ (c.b50.toInt : ℝ) / 50 := by
        have : (0 : ℝ) ≤ (c.b50.toInt : ℝ) := by exact_mod_cast hb_nn
        positivity
      rw [abs_of_nonneg hbR]
      have hc3 : (⟨false, 400000000000⟩ : SInt).toInt = 400000000000 := rfl
      rw [hc3] at hatom
      have hatomR :
          (0 : ℝ) ≤ (((c.La12.toInt : ℝ) - 1000 * (c.v9.toInt : ℝ) - 1000000000000) * 125000 +
            2500000 * (c.u9.toInt : ℝ) * (c.b50.toInt : ℝ)) +
            (50000 * (c.v9.toInt : ℝ) * ((c.b50.toInt : ℝ) * (c.b50.toInt : ℝ)) +
            400000000000 * ((c.b50.toInt : ℝ) * (c.b50.toInt : ℝ) * (c.b50.toInt : ℝ))) := by
        exact_mod_cast hatom
      dsimp [b]
      nlinarith
  · by_cases hyl : y < -10
    · have hyb_le : y ≤ b := by linarith
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hyb_le), abs_of_neg (by linarith)]
      unfold checkLeftTailSInt at hltail
      simp only [Bool.and_eq_true, SInt.ble_iff_toInt_le, SInt.toInt_zero,
        SInt.toInt_negate, saddI_toInt, ssubI_toInt, smulI_toInt, snatI_toInt] at hltail
      have hc3 : (⟨true, 400000000000⟩ : SInt).toInt = -400000000000 := rfl
      rw [hc3] at hltail
      rcases hltail with ⟨⟨⟨hT0, hT1⟩, hT2⟩, hT3⟩
      let c0 : ℝ := (c.La12.toInt : ℝ) - 1000 * (c.v9.toInt : ℝ) - 1000000000000
      let c1 : ℝ := 1000 * (c.u9.toInt : ℝ)
      let c2 : ℝ := 1000 * (c.v9.toInt : ℝ)
      let c3 : ℝ := -400000000000
      have hT0R : 0 ≤ ((c0 - 10 * c1) + 100 * c2) - 1000 * c3 := by dsimp [c0, c1, c2, c3]; exact_mod_cast hT0
      have hT1R : 0 ≤ -((c1 - 20 * c2) + 300 * c3) := by dsimp [c1, c2, c3]; exact_mod_cast hT1
      have hT2R : 0 ≤ c2 - 30 * c3 := by dsimp [c2, c3]; exact_mod_cast hT2
      have hT3R : 0 ≤ -c3 := by dsimp [c3]; exact_mod_cast hT3
      let s : ℝ := -10 - y
      have hs : 0 ≤ s := by dsimp [s]; linarith
      have hid :
          (c.La12.toInt : ℝ) / 1000000000000 - (c.v9.toInt : ℝ) / 1000000000 +
            ((c.u9.toInt : ℝ) / 1000000000) * y + ((c.v9.toInt : ℝ) / 1000000000) * y ^ 2 +
            (2 / 5 : ℝ) * (-y) ^ 3 - 1 =
            ((((c0 - 10 * c1) + 100 * c2) - 1000 * c3) +
              (-((c1 - 20 * c2) + 300 * c3)) * s +
              (c2 - 30 * c3) * s ^ 2 + (-c3) * s ^ 3) / 1000000000000 := by
        dsimp [c0, c1, c2, c3, s]
        ring
      rw [hid]
      exact div_nonneg (by nlinarith [sq_nonneg s, pow_nonneg hs 3]) (by norm_num)
    · by_cases hyr : 10 < y
      · have hyb_not : y ∉ Set.Iic b := by
          simp only [Set.mem_Iic]
          linarith
        rw [Set.indicator_of_notMem hyb_not, abs_of_pos (by linarith)]
        unfold checkRightTailSInt at hrtail
        simp only [Bool.and_eq_true, SInt.ble_iff_toInt_le, SInt.toInt_zero,
          saddI_toInt, ssubI_toInt, smulI_toInt, snatI_toInt] at hrtail
        have hc3 : (⟨false, 400000000000⟩ : SInt).toInt = 400000000000 := rfl
        rw [hc3] at hrtail
        rcases hrtail with ⟨⟨⟨hT0, hT1⟩, hT2⟩, hT3⟩
        let c0 : ℝ := (c.La12.toInt : ℝ) - 1000 * (c.v9.toInt : ℝ)
        let c1 : ℝ := 1000 * (c.u9.toInt : ℝ)
        let c2 : ℝ := 1000 * (c.v9.toInt : ℝ)
        let c3 : ℝ := 400000000000
        have hT0R : 0 ≤ (c0 + 10 * c1) + (100 * c2 + 1000 * c3) := by dsimp [c0, c1, c2, c3]; exact_mod_cast hT0
        have hT1R : 0 ≤ (c1 + 20 * c2) + 300 * c3 := by dsimp [c1, c2, c3]; exact_mod_cast hT1
        have hT2R : 0 ≤ c2 + 30 * c3 := by dsimp [c2, c3]; exact_mod_cast hT2
        have hT3R : 0 ≤ c3 := by dsimp [c3]; exact_mod_cast hT3
        let s : ℝ := y - 10
        have hs : 0 ≤ s := by dsimp [s]; linarith
        have hid :
            (c.La12.toInt : ℝ) / 1000000000000 - (c.v9.toInt : ℝ) / 1000000000 +
              ((c.u9.toInt : ℝ) / 1000000000) * y + ((c.v9.toInt : ℝ) / 1000000000) * y ^ 2 +
              (2 / 5 : ℝ) * y ^ 3 - 0 =
              (((c0 + 10 * c1) + (100 * c2 + 1000 * c3)) +
                ((c1 + 20 * c2) + 300 * c3) * s +
                (c2 + 30 * c3) * s ^ 2 + c3 * s ^ 3) / 1000000000000 := by
          dsimp [c0, c1, c2, c3, s]
          ring
        rw [hid]
        exact div_nonneg (by nlinarith [sq_nonneg s, pow_nonneg hs 3]) (by norm_num)
      · have hy_lo : -10 ≤ y := le_of_not_gt hyl
        have hy_hi : y ≤ 10 := le_of_not_gt hyr
        rcases le_total y 0 with hy0 | hy0
        · obtain ⟨iv, hmem, hiv1, hiv2⟩ :=
            checkContiguousIntervalsSInt_cover hcov_neg
              (show ((⟨true, 4000⟩ : SInt).toInt : ℝ) / 400 ≤ y by
                have h0 : (⟨true, 4000⟩ : SInt).toInt = -4000 := rfl
                rw [h0]; push_cast; linarith)
              (show y ≤ (SInt.zero.toInt : ℝ) / 400 by
                rw [SInt.toInt_zero]; push_cast; linarith)
          have hsub := hall_neg iv hmem
          unfold checkDualSubintervalSInt at hsub
          dsimp only at hsub
          rw [abs_of_nonpos hy0]
          cases hs1 : SInt.ble iv.2 (smulI (snatI 8) c.b50)
          · rw [hs1] at hsub
            cases hs2 : SInt.ble (smulI (snatI 8) c.b50) iv.1
            · rw [hs2] at hsub
              simp at hsub
            · rw [hs2] at hsub
              simp only [Bool.false_eq_true, ↓reduceIte] at hsub
              have hb_le_l : b ≤ (iv.1.toInt : ℝ) / 400 := by
                dsimp [b]
                have hleI := (SInt.ble_iff_toInt_le _ _).mp hs2
                simp only [smulI_toInt, snatI_toInt] at hleI
                have : 8 * (c.b50.toInt : ℝ) ≤ (iv.1.toInt : ℝ) := by exact_mod_cast hleI
                linarith
              have hyb_not : y ∉ Set.Iic b := by
                simp only [Set.mem_Iic]
                exact not_le.mpr (lt_of_le_of_ne (hb_le_l.trans hiv1) (Ne.symm hyb))
              rw [Set.indicator_of_notMem hyb_not]
              have hb := checkCubicBernstein400SInt_sound hsub hiv1 hiv2
              simp only [ssubI_toInt, smulI_toInt, snatI_toInt] at hb
              have hc3 : (⟨true, 400000000000⟩ : SInt).toInt = -400000000000 := rfl
              rw [hc3] at hb
              push_cast at hb
              linarith
          · rw [hs1] at hsub
            simp only [↓reduceIte] at hsub
            have hr_le_b : (iv.2.toInt : ℝ) / 400 ≤ b := by
              dsimp [b]
              have hleI := (SInt.ble_iff_toInt_le _ _).mp hs1
              simp only [smulI_toInt, snatI_toInt] at hleI
              have : (iv.2.toInt : ℝ) ≤ 8 * (c.b50.toInt : ℝ) := by exact_mod_cast hleI
              linarith
            rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hiv2.trans hr_le_b))]
            have hb := checkCubicBernstein400SInt_sound hsub hiv1 hiv2
            simp only [ssubI_toInt, smulI_toInt, snatI_toInt] at hb
            have hc3 : (⟨true, 400000000000⟩ : SInt).toInt = -400000000000 := rfl
            rw [hc3] at hb
            push_cast at hb
            linarith
        · obtain ⟨iv, hmem, hiv1, hiv2⟩ :=
            checkContiguousIntervalsSInt_cover hcov_pos
              (show (SInt.zero.toInt : ℝ) / 400 ≤ y by
                rw [SInt.toInt_zero]; push_cast; linarith)
              (show y ≤ ((⟨false, 4000⟩ : SInt).toInt : ℝ) / 400 by
                have h0 : (⟨false, 4000⟩ : SInt).toInt = 4000 := rfl
                rw [h0]; push_cast; linarith)
          have hsub := hall_pos iv hmem
          unfold checkDualSubintervalSInt at hsub
          dsimp only at hsub
          rw [abs_of_nonneg hy0]
          cases hs1 : SInt.ble iv.2 (smulI (snatI 8) c.b50)
          · rw [hs1] at hsub
            cases hs2 : SInt.ble (smulI (snatI 8) c.b50) iv.1
            · rw [hs2] at hsub
              simp at hsub
            · rw [hs2] at hsub
              simp only [Bool.false_eq_true, ↓reduceIte] at hsub
              have hb_le_l : b ≤ (iv.1.toInt : ℝ) / 400 := by
                dsimp [b]
                have hleI := (SInt.ble_iff_toInt_le _ _).mp hs2
                simp only [smulI_toInt, snatI_toInt] at hleI
                have : 8 * (c.b50.toInt : ℝ) ≤ (iv.1.toInt : ℝ) := by exact_mod_cast hleI
                linarith
              have hyb_not : y ∉ Set.Iic b := by
                simp only [Set.mem_Iic]
                exact not_le.mpr (lt_of_le_of_ne (hb_le_l.trans hiv1) (Ne.symm hyb))
              rw [Set.indicator_of_notMem hyb_not]
              have hb := checkCubicBernstein400SInt_sound hsub hiv1 hiv2
              simp only [ssubI_toInt, smulI_toInt, snatI_toInt] at hb
              have hc3 : (⟨false, 400000000000⟩ : SInt).toInt = 400000000000 := rfl
              rw [hc3] at hb
              push_cast at hb
              linarith
          · rw [hs1] at hsub
            simp only [↓reduceIte] at hsub
            have hr_le_b : (iv.2.toInt : ℝ) / 400 ≤ b := by
              dsimp [b]
              have hleI := (SInt.ble_iff_toInt_le _ _).mp hs1
              simp only [smulI_toInt, snatI_toInt] at hleI
              have : (iv.2.toInt : ℝ) ≤ 8 * (c.b50.toInt : ℝ) := by exact_mod_cast hleI
              linarith
            rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hiv2.trans hr_le_b))]
            have hb := checkCubicBernstein400SInt_sound hsub hiv1 hiv2
            simp only [ssubI_toInt, smulI_toInt, snatI_toInt] at hb
            have hc3 : (⟨false, 400000000000⟩ : SInt).toInt = 400000000000 := rfl
            rw [hc3] at hb
            push_cast at hb
            linarith

private theorem checkN1DualCellCover_sound :
    ∀ {cells : List N1DualCell} {cur50 target50 : SInt},
      checkN1DualCellCover cur50 target50 cells = true →
      ∀ {x : ℝ}, (cur50.toInt : ℝ) / 50 ≤ x → x ≤ (target50.toInt : ℝ) / 50 →
        ∃ c ∈ cells, (c.a50.toInt : ℝ) / 50 ≤ x ∧ x ≤ (c.b50.toInt : ℝ) / 50 ∧
          checkN1DualCell c = true
  | [], _, _, h, _, _, _ => by simp [checkN1DualCellCover] at h
  | [c], cur50, target50, h, x, hlo, hhi => by
      change (SInt.beqVal c.a50 cur50 && checkN1DualCell c && SInt.beqVal c.b50 target50) = true at h
      simp only [Bool.and_eq_true, SInt.beqVal_iff_toInt_eq] at h
      rcases h with ⟨⟨ha, hc⟩, hb⟩
      exact ⟨c, List.mem_singleton_self _, by rw [ha]; exact hlo, by rw [hb]; exact hhi, hc⟩
  | c :: next :: tail, cur50, target50, h, x, hlo, hhi => by
      change (SInt.beqVal c.a50 cur50 && checkN1DualCell c &&
        checkN1DualCellCover c.b50 target50 (next :: tail)) = true at h
      simp only [Bool.and_eq_true, SInt.beqVal_iff_toInt_eq] at h
      rcases h with ⟨⟨ha, hc⟩, hrest⟩
      rcases le_total x ((c.b50.toInt : ℝ) / 50) with hxb | hbx
      · exact ⟨c, List.mem_cons_self, by rw [ha]; exact hlo, hxb, hc⟩
      · obtain ⟨c', hmem, hc1, hc2, hc'⟩ := checkN1DualCellCover_sound hrest hbx hhi
        exact ⟨c', List.mem_cons_of_mem _ hmem, hc1, hc2, hc'⟩

private theorem n1_dual_chunk_lookup {x : ℝ} (hx_lo : (-2 : ℝ) ≤ x) (hx_hi : x ≤ 1) :
    ∃ c : N1DualCell, (c.a50.toInt : ℝ) / 50 ≤ x ∧ x ≤ (c.b50.toInt : ℝ) / 50 ∧
      checkN1DualCell c = true := by
  have c_m100 : ((⟨true, 100⟩ : SInt).toInt : ℝ) / 50 = -2 := by change ((-100 : ℤ) : ℝ) / 50 = -2; norm_num
  have c_m70 : ((⟨true, 70⟩ : SInt).toInt : ℝ) / 50 = -70 / 50 := by change ((-70 : ℤ) : ℝ) / 50 = -70 / 50; norm_num
  have c_m40 : ((⟨true, 40⟩ : SInt).toInt : ℝ) / 50 = -40 / 50 := by change ((-40 : ℤ) : ℝ) / 50 = -40 / 50; norm_num
  have c_m10 : ((⟨true, 10⟩ : SInt).toInt : ℝ) / 50 = -10 / 50 := by change ((-10 : ℤ) : ℝ) / 50 = -10 / 50; norm_num
  have c_p20 : ((⟨false, 20⟩ : SInt).toInt : ℝ) / 50 = 20 / 50 := by change ((20 : ℤ) : ℝ) / 50 = 20 / 50; norm_num
  have c_p50 : ((⟨false, 50⟩ : SInt).toInt : ℝ) / 50 = 1 := by change ((50 : ℤ) : ℝ) / 50 = 1; norm_num
  rcases le_total x (-70 / 50) with h1 | h1
  · obtain ⟨c, _, hlo, hhi, hc⟩ := checkN1DualCellCover_sound n1DualChunk0_verified (x := x)
      (by rw [c_m100]; exact hx_lo) (by rw [c_m70]; exact h1)
    exact ⟨c, hlo, hhi, hc⟩
  · rcases le_total x (-40 / 50) with h2 | h2
    · obtain ⟨c, _, hlo, hhi, hc⟩ := checkN1DualCellCover_sound n1DualChunk1_verified (x := x)
        (by rw [c_m70]; exact h1) (by rw [c_m40]; exact h2)
      exact ⟨c, hlo, hhi, hc⟩
    · rcases le_total x (-10 / 50) with h3 | h3
      · obtain ⟨c, _, hlo, hhi, hc⟩ := checkN1DualCellCover_sound n1DualChunk2_verified (x := x)
          (by rw [c_m40]; exact h2) (by rw [c_m10]; exact h3)
        exact ⟨c, hlo, hhi, hc⟩
      · rcases le_total x (20 / 50) with h4 | h4
        · obtain ⟨c, _, hlo, hhi, hc⟩ := checkN1DualCellCover_sound n1DualChunk3_verified (x := x)
            (by rw [c_m10]; exact h3) (by rw [c_p20]; exact h4)
          exact ⟨c, hlo, hhi, hc⟩
        · obtain ⟨c, _, hlo, hhi, hc⟩ := checkN1DualCellCover_sound n1DualChunk4_verified (x := x)
            (by rw [c_p20]; exact h4) (by rw [c_p50]; exact hx_hi)
          exact ⟨c, hlo, hhi, hc⟩

/-- Main pointwise consequence of `n1DualChunk0_verified`..`n1DualChunk4_verified`
(`j:finite:n1-dual`): for every `x ∈ [-2, 1]`, there exist `b L_a u v : ℝ` with `x ≤ b`,
`L_a ≤ gaussianCDF x`, and
`0 ≤ L_a - v + u * y + v * y^2 + (2 / 5) * |y|^3 - (Set.Iic b).indicator 1 y` for all `y : ℝ`. -/
theorem n1_dual_cover_pointwise {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 1) :
    ∃ b L_a u v : ℝ,
      x ≤ b ∧
      L_a ≤ gaussianCDF x ∧
      ∀ y : ℝ,
        0 ≤ L_a - v + u * y + v * y ^ 2 + (2 / 5 : ℝ) * |y| ^ 3 -
          (Set.Iic b).indicator (fun _ => (1 : ℝ)) y := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  obtain ⟨c, hax, hxb, hc⟩ := n1_dual_chunk_lookup hx_lo hx_hi
  obtain ⟨hLa, hpoly⟩ := checkN1DualCell_sound hc
  refine ⟨(c.b50.toInt : ℝ) / 50, (c.La12.toInt : ℝ) / 1000000000000,
    (c.u9.toInt : ℝ) / 1000000000, (c.v9.toInt : ℝ) / 1000000000, hxb, ?_, hpoly⟩
  exact hLa.trans (gaussianCDF_mono hax)

end

end BerryEsseen
