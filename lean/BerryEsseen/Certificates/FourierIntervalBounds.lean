module

public import BerryEsseen.Certificates.PrawitzCellData
public import BerryEsseen.Analysis.FourierClosedRouteActual
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Outward Fixed-Point Interval and 2-Jet Enclosures (`FourierIntervalBounds`)

This module implements the kernel-executable `2^60`-scaled fixed-point outward
interval (`SInt`, `DInterval`) and whole-panel second-order Taylor jet (`Jet2`)
arithmetic, elementary transcendental enclosures (`pi`, `sinCosChecked`,
`expNegUnitChecked`, `profileA0Checked`, `cosSubGaussianChecked`), Prawitz kernel
2-jet builders (`cotDefChecked`, `kernelModeChecked`, `kernelNormalCorrChecked`),
and endpoint/tail upper bounds (`endpointLUpperChecked`, `endpointNUpperChecked`,
`endpointHUpperChecked`, `sharpenedTailUpperChecked`), together with their
complete real soundness theorems.

All executable functions operate exclusively on `Bool` and `Nat` GMP primitives
with structural recursion so kernel `rfl` verification executes at native speed.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Computable `SInt`, `DInterval`, and `Jet2` Core (Pure `Bool` / `Nat` Primitives) -/

/-- Squared grid scale `G^2 = 2^120` used in outward reciprocal scaling. -/
def prawitzGridScaleSq : Nat :=
  Nat.mul prawitzGridScale prawitzGridScale

/-- Floor division by `prawitzGridScale = 2^60`. -/
@[inline] def scaleFloor (n : Nat) : Nat :=
  Nat.div n 1152921504606846976

/-- Ceiling division by `prawitzGridScale = 2^60`. -/
@[inline] def scaleCeil (n : Nat) : Nat :=
  Nat.div (Nat.add n 1152921504606846975) 1152921504606846976

/-- Ceiling division of `n` by `d` (`1 ≤ d`). -/
@[inline] def natDivCeil (n d : Nat) : Nat :=
  Nat.div (Nat.add n (Nat.sub d 1)) d

/-- Zero signed grid integer `+0`. -/
@[inline] def SInt.zero : SInt :=
  ⟨false, 0⟩

/-- Nonnegative unscaled grid integer `+n`. -/
@[inline] def SInt.ofNatUnscaled (n : Nat) : SInt :=
  ⟨false, n⟩

/-- Sign negation (`SInt.toInt ⟨true, 0⟩ = 0`). -/
@[inline] def SInt.negate (a : SInt) : SInt :=
  ⟨!a.neg, a.mag⟩

/-- Sign-magnitude addition using only `Bool` and `Nat` primitives. -/
def SInt.add (a b : SInt) : SInt :=
  match a.neg, b.neg with
  | false, false => ⟨false, Nat.add a.mag b.mag⟩
  | true, true => ⟨true, Nat.add a.mag b.mag⟩
  | false, true =>
      if Nat.ble b.mag a.mag then ⟨false, Nat.sub a.mag b.mag⟩
      else ⟨true, Nat.sub b.mag a.mag⟩
  | true, false =>
      if Nat.ble a.mag b.mag then ⟨false, Nat.sub b.mag a.mag⟩
      else ⟨true, Nat.sub a.mag b.mag⟩

/-- Sign-magnitude subtraction `a - b`. -/
@[inline] def SInt.sub (a b : SInt) : SInt :=
  SInt.add a (SInt.negate b)

/-- Unscaled sign-magnitude product `a.toInt * b.toInt`, normalizing `0`. -/
@[inline] def SInt.mulUnscaled (a b : SInt) : SInt :=
  let m := Nat.mul a.mag b.mag
  if Nat.beq m 0 then ⟨false, 0⟩ else ⟨Bool.xor a.neg b.neg, m⟩

/-- Total order `a.toReal ≤ b.toReal`, handling `-0 == +0` safely. -/
def SInt.ble (a b : SInt) : Bool :=
  if Nat.beq a.mag 0 && Nat.beq b.mag 0 then true
  else if a.neg then
    if b.neg then Nat.ble b.mag a.mag else true
  else
    if b.neg then false else Nat.ble a.mag b.mag

/-- Strict order `a.toReal < b.toReal`. -/
@[inline] def SInt.blt (a b : SInt) : Bool :=
  !SInt.ble b a

/-- Floor division of `a.toInt` by `d : Nat` (`1 ≤ d`). -/
@[inline] def SInt.fdivNat (a : SInt) (d : Nat) : SInt :=
  if a.neg then ⟨true, natDivCeil a.mag d⟩
  else ⟨false, Nat.div a.mag d⟩

/-- Ceiling division of `a.toInt` by `d : Nat` (`1 ≤ d`). -/
@[inline] def SInt.cdivNat (a : SInt) (d : Nat) : SInt :=
  if a.neg then ⟨true, Nat.div a.mag d⟩
  else ⟨false, natDivCeil a.mag d⟩

/-- Minimum of two `SInt` endpoints. -/
@[inline] def SInt.min (a b : SInt) : SInt :=
  if SInt.ble a b then a else b

/-- Maximum of two `SInt` endpoints. -/
@[inline] def SInt.max (a b : SInt) : SInt :=
  if SInt.ble a b then b else a

/-- Clamps negative values up to `SInt.zero`. -/
@[inline] def SInt.maxZero (a : SInt) : SInt :=
  if a.neg then SInt.zero else a

/-- Exact `[0, 0]` interval. -/
@[inline] def DInterval.zero : DInterval :=
  ⟨SInt.zero, SInt.zero⟩

/-- Exact natural number point interval `[k, k]`. -/
@[inline] def DInterval.ofNat (k : Nat) : DInterval :=
  let v : SInt := ⟨false, Nat.mul prawitzGridScale k⟩
  ⟨v, v⟩

/-- Outward `2^60`-grid enclosure of a nonnegative rational `q : URat`. -/
def DInterval.ofURat (q : URat) : DInterval :=
  let pg := Nat.mul prawitzGridScale q.num
  ⟨⟨false, Nat.div pg q.den⟩,
   ⟨false, Nat.div (Nat.add (Nat.sub q.den 1) pg) q.den⟩⟩

/-- Outward interval hull enclosing `[qL.toReal, qR.toReal]`. -/
@[inline] def DInterval.hullURat (qL qR : URat) : DInterval :=
  ⟨(DInterval.ofURat qL).lo, (DInterval.ofURat qR).hi⟩

/-- Strict lower-endpoint positivity guard `0 < a.lo.toReal`. -/
@[inline] def DInterval.posGuard (a : DInterval) : Bool :=
  SInt.blt SInt.zero a.lo

/-- Lower-endpoint nonnegativity guard `0 ≤ a.lo.toReal`. -/
@[inline] def DInterval.nonnegGuard (a : DInterval) : Bool :=
  SInt.ble SInt.zero a.lo

/-- Outward interval addition. -/
@[inline] def DInterval.add (a b : DInterval) : DInterval :=
  ⟨SInt.add a.lo b.lo, SInt.add a.hi b.hi⟩

/-- Outward interval negation. -/
@[inline] def DInterval.neg (a : DInterval) : DInterval :=
  ⟨SInt.negate a.hi, SInt.negate a.lo⟩

/-- Outward interval subtraction. -/
@[inline] def DInterval.sub (a b : DInterval) : DInterval :=
  DInterval.add a (DInterval.neg b)

/-- Outward division of an interval by a positive natural number `d`. -/
@[inline] def DInterval.divNat (a : DInterval) (d : Nat) : DInterval :=
  ⟨SInt.fdivNat a.lo d, SInt.cdivNat a.hi d⟩

/-- Exact scalar multiplication of an interval by a nonnegative natural number `k`. -/
@[inline] def DInterval.mulNat (k : Nat) (a : DInterval) : DInterval :=
  ⟨⟨a.lo.neg, Nat.mul k a.lo.mag⟩, ⟨a.hi.neg, Nat.mul k a.hi.mag⟩⟩

/-- Outward interval multiplication via 9-quadrant sign dispatch (2 `Nat.mul`s per call
in 8 of 9 sign quadrants, and `DInterval.zero` when `0 ≤ lo ≤ x ≤ hi ≤ 0` forces `0`). -/
def DInterval.mul (a b : DInterval) : DInterval :=
  let alo := a.lo.mag
  let ahi := a.hi.mag
  let blo := b.lo.mag
  let bhi := b.hi.mag
  match a.lo.neg, a.hi.neg, b.lo.neg, b.hi.neg with
  | false, false, false, false =>
      ⟨⟨false, scaleFloor (Nat.mul alo blo)⟩, ⟨false, scaleCeil (Nat.mul ahi bhi)⟩⟩
  | false, false, true, true =>
      ⟨⟨true, scaleCeil (Nat.mul ahi blo)⟩, ⟨true, scaleFloor (Nat.mul alo bhi)⟩⟩
  | true, true, false, false =>
      ⟨⟨true, scaleCeil (Nat.mul alo bhi)⟩, ⟨true, scaleFloor (Nat.mul ahi blo)⟩⟩
  | true, true, true, true =>
      ⟨⟨false, scaleFloor (Nat.mul ahi bhi)⟩, ⟨false, scaleCeil (Nat.mul alo blo)⟩⟩
  | false, false, true, false =>
      ⟨⟨true, scaleCeil (Nat.mul ahi blo)⟩, ⟨false, scaleCeil (Nat.mul ahi bhi)⟩⟩
  | true, false, false, false =>
      ⟨⟨true, scaleCeil (Nat.mul alo bhi)⟩, ⟨false, scaleCeil (Nat.mul ahi bhi)⟩⟩
  | true, true, true, false =>
      ⟨⟨true, scaleCeil (Nat.mul alo bhi)⟩, ⟨false, scaleCeil (Nat.mul alo blo)⟩⟩
  | true, false, true, true =>
      ⟨⟨true, scaleCeil (Nat.mul ahi blo)⟩, ⟨false, scaleCeil (Nat.mul alo blo)⟩⟩
  | true, false, true, false =>
      let loMag := Nat.max (Nat.mul alo bhi) (Nat.mul ahi blo)
      let hiMag := Nat.max (Nat.mul alo blo) (Nat.mul ahi bhi)
      ⟨⟨true, scaleCeil loMag⟩, ⟨false, scaleCeil hiMag⟩⟩
  | _, _, _, _ => DInterval.zero

/-- Upper endpoint `(DInterval.mul a b).hi` computed directly without `.lo` products. -/
def DInterval.mulHi (a b : DInterval) : SInt :=
  let alo := a.lo.mag
  let ahi := a.hi.mag
  let blo := b.lo.mag
  let bhi := b.hi.mag
  match a.lo.neg, a.hi.neg, b.lo.neg, b.hi.neg with
  | false, false, false, false => ⟨false, scaleCeil (Nat.mul ahi bhi)⟩
  | false, false, true, true => ⟨true, scaleFloor (Nat.mul alo bhi)⟩
  | true, true, false, false => ⟨true, scaleFloor (Nat.mul ahi blo)⟩
  | true, true, true, true => ⟨false, scaleCeil (Nat.mul alo blo)⟩
  | false, false, true, false => ⟨false, scaleCeil (Nat.mul ahi bhi)⟩
  | true, false, false, false => ⟨false, scaleCeil (Nat.mul ahi bhi)⟩
  | true, true, true, false => ⟨false, scaleCeil (Nat.mul alo blo)⟩
  | true, false, true, true => ⟨false, scaleCeil (Nat.mul alo blo)⟩
  | true, false, true, false =>
      ⟨false, scaleCeil (Nat.max (Nat.mul alo blo) (Nat.mul ahi bhi))⟩
  | _, _, _, _ => SInt.zero

/-- Nonnegative outward interval squaring `x ↦ x^2` via sign dispatch. -/
def DInterval.sq (a : DInterval) : DInterval :=
  let alo := a.lo.mag
  let ahi := a.hi.mag
  match a.lo.neg, a.hi.neg with
  | false, false => ⟨⟨false, scaleFloor (Nat.mul alo alo)⟩, ⟨false, scaleCeil (Nat.mul ahi ahi)⟩⟩
  | true, true => ⟨⟨false, scaleFloor (Nat.mul ahi ahi)⟩, ⟨false, scaleCeil (Nat.mul alo alo)⟩⟩
  | true, false =>
      let m := Nat.max alo ahi
      ⟨SInt.zero, ⟨false, scaleCeil (Nat.mul m m)⟩⟩
  | false, true => DInterval.zero

/-- Continuation combinator preserving C++ kernel WHNF cache pointer identity. -/
@[inline] def SInt.letForce {α : Type} (s : SInt) (k : SInt → α) : α := k s

/-- Continuation combinator on `DInterval` preserving C++ kernel WHNF cache pointer identity. -/
@[inline] def DInterval.letForce {α : Type} (I : DInterval) (k : DInterval → α) : α := k I

/-- Structural-fuel binary exponentiation helper for `DInterval.pow`. -/
def DInterval.powAux (fuel : Nat) (a : DInterval) (n : Nat) : DInterval :=
  match fuel with
  | 0 => DInterval.ofNat 1
  | fuel' + 1 =>
    if Nat.beq n 0 then DInterval.ofNat 1
    else if Nat.beq n 1 then a
    else
      let half := DInterval.powAux fuel' (DInterval.sq a) (Nat.div n 2)
      if Nat.beq (Nat.mod n 2) 0 then half
      else DInterval.mul half a

/-- Outward interval power `x ↦ x^n` via binary exponentiation. -/
@[inline] def DInterval.pow (a : DInterval) (n : Nat) : DInterval :=
  DInterval.powAux n a n

/-- Outward reciprocal `x ↦ 1 / x` for intervals satisfying `a.posGuard = true`. -/
def DInterval.invPos (a : DInterval) : DInterval :=
  let loMag := Nat.div prawitzGridScaleSq a.hi.mag
  let hiMag := Nat.div (Nat.add prawitzGridScaleSq (Nat.sub a.lo.mag 1)) a.lo.mag
  ⟨⟨false, loMag⟩, ⟨false, hiMag⟩⟩

/-- Outward quotient `a / b` when `b.posGuard = true`. -/
@[inline] def DInterval.divPos (a b : DInterval) : DInterval :=
  DInterval.mul a (DInterval.invPos b)

/-- Coarse `2^16`-stepping seed finder for integer square root. -/
def isqrtCoarseAux (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.ble (Nat.mul s s) n then
      isqrtCoarseAux fuel' n (Nat.mul s 65536)
    else s

/-- Medium `2^4`-stepping refinement for integer square root. -/
def isqrtMidAux (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    let s1 := Nat.div s 16
    if Nat.ble n (Nat.mul s1 s1) then
      isqrtMidAux fuel' n s1
    else s

/-- Structural Heron iteration for integer square root. -/
def isqrtNewtonAux (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.beq s 0 then 0
    else
      let s1 := Nat.div (Nat.add s (Nat.div n s)) 2
      if Nat.ble s s1 then s
      else isqrtNewtonAux fuel' n s1

/-- Computable integer square root with warm `2^61` Heron seed on `[1/8, 4)` radicands. -/
def isqrtNat (n : Nat) : Nat :=
  if Nat.beq n 0 then 0
  else
    let q := scaleFloor n
    let s2 :=
      if Nat.ble 144115188075855872 q && Nat.ble q 4611686018427387903 then
        isqrtNewtonAux 10 n 2305843009213693952
      else
        let s0 := isqrtCoarseAux 8 n 1
        let s1 := isqrtMidAux 4 n s0
        isqrtNewtonAux 12 n s1
    if Nat.ble (Nat.mul s2 s2) n then s2 else Nat.sub s2 1

/-- Checked outward square root `x ↦ √x` on nonnegative intervals, reusing `slo`
when `nlo` and `nhi` are close and verifying the integer square-root brackets
directly via `Nat.ble` so soundness requires no convergence proof for `isqrtNat`. -/
def DInterval.sqrtChecked (a : DInterval) : Option DInterval :=
  if a.nonnegGuard && SInt.ble SInt.zero a.hi then
    let nlo := Nat.mul prawitzGridScale a.lo.mag
    let nhi := Nat.mul prawitzGridScale a.hi.mag
    let slo := isqrtNat nlo
    let slo1 := Nat.add slo 1
    let shi :=
      if Nat.beq nlo nhi then
        if Nat.beq (Nat.mul slo slo) nlo then slo else slo1
      else if Nat.ble nhi (Nat.mul slo1 slo1) then
        slo1
      else
        let rhi :=
          if !Nat.beq slo 0 && Nat.ble a.hi.mag (Nat.mul 4 a.lo.mag) then
            let s0 := Nat.div (Nat.add slo (Nat.div nhi slo)) 2
            let s2 := isqrtNewtonAux 6 nhi (Nat.add s0 1)
            if Nat.ble (Nat.mul s2 s2) nhi then s2 else Nat.sub s2 1
          else
            isqrtNat nhi
        if Nat.beq (Nat.mul rhi rhi) nhi then rhi else Nat.add rhi 1
    if Nat.ble (Nat.mul slo slo) nlo && Nat.ble nhi (Nat.mul shi shi) then
      some ⟨⟨false, slo⟩, ⟨false, shi⟩⟩
    else none
  else none

/-- Checked strictly positive outward square root `x ↦ √x`, certifying `y.posGuard = true`. -/
def DInterval.sqrtCheckedPos (a : DInterval) : Option DInterval :=
  if a.posGuard then
    match DInterval.sqrtChecked a with
    | none => none
    | some y => if y.posGuard then some y else none
  else none

/-! ### 1.2 Computable Transcendental and Profile Constant Enclosures -/

/-- Outward `2^60`-grid enclosure of `Real.pi` (`3.14159265358979323846 < π < ...47`). -/
def DInterval.pi : DInterval :=
  ⟨⟨false, 3622009729038561421⟩, ⟨false, 3622009729038561422⟩⟩

/-- Pre-evaluated outward `2^60`-grid enclosure `DInterval.invPos DInterval.pi` of `1 / π`. -/
def DInterval.invPiVal : DInterval :=
  ⟨⟨false, 366986312910250153⟩, ⟨false, 366986312910250154⟩⟩

/-- Pre-evaluated lower endpoint `(DInterval.mul (DInterval.ofNat 2) DInterval.pi).lo`. -/
def DInterval.twoPiLoVal : SInt :=
  ⟨false, 7244019458077122842⟩

/-- Clamps an interval to `[-1, 1]` while preserving validity for values in `[-1, 1]`. -/
def DInterval.clampUnit (a : DInterval) : DInterval :=
  let one := (DInterval.ofNat 1).hi
  let negOne := SInt.negate one
  ⟨SInt.max a.lo negOne, SInt.min a.hi one⟩

/-- Binary-splitting product `∏_{j=0}^{len-1} (lo + j + 1)` with structural fuel. -/
def prodRangeAux (fuel lo len : Nat) : Nat :=
  match fuel with
  | 0 => 1
  | fuel' + 1 =>
    if Nat.beq len 0 then 1
    else if Nat.beq len 1 then Nat.add lo 1
    else
      let half := Nat.div len 2
      Nat.mul (prodRangeAux fuel' lo half)
        (prodRangeAux fuel' (Nat.add lo half) (Nat.sub len half))

/-- Computable factorial using logarithmic-depth binary splitting. -/
@[inline] def factNat (k : Nat) : Nat :=
  prodRangeAux k 0 k

/-- Logarithmic-depth binary-tree interval sum `∑_{j=0}^{len-1} term (lo + j)`. -/
def DInterval.sumRangeAux (fuel : Nat) (term : Nat → DInterval) (lo len : Nat) : DInterval :=
  match fuel with
  | 0 => DInterval.zero
  | fuel' + 1 =>
    if Nat.beq len 0 then DInterval.zero
    else if Nat.beq len 1 then term lo
    else
      let half := Nat.div len 2
      (DInterval.sumRangeAux fuel' term lo half).letForce fun left =>
        (DInterval.sumRangeAux fuel' term (Nat.add lo half) (Nat.sub len half)).letForce fun right =>
          DInterval.add left right

/-- Single `(-1)^k * mI^(2*k) / (2*k)!` cosine Taylor term. -/
def DInterval.cosTerm (mI : DInterval) (k : Nat) : DInterval :=
  let deg := Nat.mul 2 k
  let p := DInterval.divNat (DInterval.pow mI deg) (factNat deg)
  if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p

/-- Log-depth partial sum `∑_{j=0}^{m-1} (-1)^j mI^(2*j) / (2*j)!`. -/
@[inline] def DInterval.cosSumAux (mI : DInterval) (n : Nat) : DInterval :=
  DInterval.sumRangeAux n (DInterval.cosTerm mI) 0 n

/-- Single `(-1)^k * mI^(2*k+1) / (2*k+1)!` sine Taylor term. -/
def DInterval.sinTerm (mI : DInterval) (k : Nat) : DInterval :=
  let deg := Nat.add (Nat.mul 2 k) 1
  let p := DInterval.divNat (DInterval.pow mI deg) (factNat deg)
  if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p

/-- Log-depth partial sum `∑_{j=0}^{m-1} (-1)^j mI^(2*j+1) / (2*j+1)!`. -/
@[inline] def DInterval.sinSumAux (mI : DInterval) (n : Nat) : DInterval :=
  DInterval.sumRangeAux n (DInterval.sinTerm mI) 0 n

/-- Iterative running-power and running-factorial loop for `(sin, cos)` Taylor partial sums:
starting at index `k` with `mPow` enclosing `r^(2*k)` and `factEven = (2*k)!`, accumulates
`rem` additional `(sin, cos)` Taylor terms `j = k, ..., k + rem - 1`. -/
def DInterval.sinCosLoopAux (mI m2 : DInterval) (rem k : Nat)
    (mPow : DInterval) (factEven : Nat) (accSin accCos : DInterval) : DInterval × DInterval :=
  match rem with
  | 0 => (accSin, accCos)
  | rem' + 1 =>
    let pCos := DInterval.divNat mPow factEven
    let termCos := if Nat.beq (Nat.mod k 2) 0 then pCos else DInterval.neg pCos
    let accCos' := DInterval.add accCos termCos
    let mPowOdd := DInterval.mul mPow mI
    let twoKPlus1 := Nat.add (Nat.mul 2 k) 1
    let factOdd := Nat.mul factEven twoKPlus1
    let pSin := DInterval.divNat mPowOdd factOdd
    let termSin := if Nat.beq (Nat.mod k 2) 0 then pSin else DInterval.neg pSin
    let accSin' := DInterval.add accSin termSin
    if Nat.beq rem' 0 then
      (accSin', accCos')
    else
      let mPow' := DInterval.mul mPow m2
      let factEven' := Nat.mul factOdd (Nat.add twoKPlus1 1)
      DInterval.sinCosLoopAux mI m2 rem' (Nat.add k 1) mPow' factEven' accSin' accCos'

/-- Checked simultaneous `(sin, cos)` outward enclosure on `[0, 7]` with range-adaptive
Taylor truncation (`8` pairs on `[0, 1/2]`, `10` on `(1/2, 1]`, `13` on `(1, 2]`,
`15` on `(2, 3]`, `18` on `(3, 4]`, `23` on `(4, 7]`). -/
def DInterval.sinCosChecked (x : DInterval) : Option (DInterval × DInterval) :=
  if x.nonnegGuard && SInt.ble x.hi (DInterval.ofNat 7).hi then
    let steps :=
      if SInt.ble x.hi ⟨false, 576460752303423488⟩ then 8
      else if SInt.ble x.hi (DInterval.ofNat 1).hi then 10
      else if SInt.ble x.hi (DInterval.ofNat 2).hi then 13
      else if SInt.ble x.hi (DInterval.ofNat 3).hi then 15
      else if SInt.ble x.hi (DInterval.ofNat 4).hi then 18
      else 23
    let m := SInt.maxZero (SInt.fdivNat (SInt.add x.lo x.hi) 2)
    let rad := SInt.max (SInt.sub m x.lo) (SInt.sub x.hi m)
    let mI : DInterval := ⟨m, m⟩
    let m2 := DInterval.mul mI mI
    let scPair := DInterval.sinCosLoopAux mI m2 steps 0 (DInterval.ofNat 1) 1 DInterval.zero DInterval.zero
    let pad := SInt.add rad ⟨false, 1⟩
    let padI : DInterval := ⟨SInt.negate pad, pad⟩
    let sI := DInterval.clampUnit (DInterval.add scPair.1 padI)
    let cI := DInterval.clampUnit (DInterval.add scPair.2 padI)
    some (sI, cI)
  else none

/-- Single `(-1)^k * sI^k / k!` negative-exponential Taylor term. -/
def DInterval.expNegTerm (sI : DInterval) (k : Nat) : DInterval :=
  let p := DInterval.divNat (DInterval.pow sI k) (factNat k)
  if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p

/-- Log-depth partial sum `∑_{j=0}^{m-1} (-1)^j sI^j / j!`. -/
@[inline] def DInterval.expNegSumAux (sI : DInterval) (n : Nat) : DInterval :=
  DInterval.sumRangeAux n (DInterval.expNegTerm sI) 0 n

/-- Iterative running-power and running-factorial loop for `exp(-s)` Taylor partial sum:
starting at index `k` with `sPow` enclosing `s^k` and `fact = k!`, accumulates
`rem` additional Taylor terms `j = k, ..., k + rem - 1`. -/
def DInterval.expNegLoopAux (sI : DInterval) (rem k : Nat)
    (sPow : DInterval) (fact : Nat) (acc : DInterval) : DInterval :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let p := DInterval.divNat sPow fact
    let term := if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p
    let acc' := DInterval.add acc term
    if Nat.beq rem' 0 then
      acc'
    else
      let sPow' := DInterval.mul sPow sI
      let fact' := Nat.mul fact (Nat.add k 1)
      DInterval.expNegLoopAux sI rem' (Nat.add k 1) sPow' fact' acc'

/-- Checked outward enclosure of `u ↦ Real.exp (-u)` for `u ∈ [0, 1]` with range-adaptive
Taylor truncation (`8` terms on `[0, 1/64]`, `10` on `(1/64, 1/16]`, `14` on `(1/16, 1/4]`,
`20` on `(1/4, 1]`) and single-evaluation shortcut on point intervals. -/
def DInterval.expNegUnitChecked (x : DInterval) : Option DInterval :=
  let oneHi := (DInterval.ofNat 1).hi
  if x.nonnegGuard && SInt.ble x.hi oneHi then
    let hiClean := SInt.maxZero x.hi
    let loClean := SInt.maxZero x.lo
    let steps :=
      if Nat.ble (Nat.mul 64 hiClean.mag) prawitzGridScale then 8
      else if Nat.ble (Nat.mul 16 hiClean.mag) prawitzGridScale then 10
      else if Nat.ble (Nat.mul 4 hiClean.mag) prawitzGridScale then 14
      else 20
    let hiPt : DInterval := ⟨hiClean, hiClean⟩
    let loPt : DInterval := ⟨loClean, loClean⟩
    let eHi := DInterval.expNegLoopAux hiPt steps 0 (DInterval.ofNat 1) 1 DInterval.zero
    let eLo :=
      if Nat.beq loClean.mag hiClean.mag then eHi
      else DInterval.expNegLoopAux loPt steps 0 (DInterval.ofNat 1) 1 DInterval.zero
    let lo := SInt.maxZero (SInt.sub eHi.lo ⟨false, 1⟩)
    let hi := SInt.min (SInt.add eLo.hi ⟨false, 1⟩) oneHi
    some ⟨lo, hi⟩
  else none

/-- Checked outward enclosure of `fourierProfileA0 = (1032 / 625) / (1 - Real.cos 4)`. -/
def DInterval.profileA0Checked : Option DInterval :=
  match DInterval.sinCosChecked (DInterval.ofNat 4) with
  | none => none
  | some (_, c4) =>
    let denom := DInterval.sub (DInterval.ofNat 1) c4
    if denom.posGuard then
      let a0 := DInterval.divPos (DInterval.ofURat ⟨1032, 625⟩) denom
      if a0.posGuard then a0.letForce fun out => some out else none
    else none

/-! ### 1.3 Computable `Jet2` Combinators, Kernel Builders, and Endpoint/Tail Caps -/

/-- Continuation combinator on `Jet2` preserving C++ kernel WHNF cache pointer identity. -/
@[inline] def Jet2.letForce {α : Type} (J : Jet2) (k : Jet2 → α) : α := k J

/-- Constant 2-jet `(c, 0, 0)`. -/
@[inline] def Jet2.const (c : DInterval) : Jet2 :=
  ⟨c, DInterval.zero, DInterval.zero⟩

/-- Identity variable 2-jet `t ↦ t` on `[a, b]`. -/
@[inline] def Jet2.var (a b : URat) : Jet2 :=
  ⟨DInterval.hullURat a b, DInterval.ofNat 1, DInterval.zero⟩

/-- Scaled variable 2-jet `t ↦ c * t` on `[a, b]`. -/
def Jet2.scaleVar (a b c : URat) : Jet2 :=
  ⟨DInterval.hullURat
      ⟨Nat.mul c.num a.num, Nat.mul c.den a.den⟩
      ⟨Nat.mul c.num b.num, Nat.mul c.den b.den⟩,
   DInterval.ofURat c,
   DInterval.zero⟩

/-- Pointwise sum of 2-jets. -/
@[inline] def Jet2.add (A B : Jet2) : Jet2 :=
  ⟨DInterval.add A.v B.v, DInterval.add A.d B.d, DInterval.add A.dd B.dd⟩

/-- Pointwise negation of a 2-jet. -/
@[inline] def Jet2.neg (A : Jet2) : Jet2 :=
  ⟨DInterval.neg A.v, DInterval.neg A.d, DInterval.neg A.dd⟩

/-- Pointwise difference of 2-jets. -/
@[inline] def Jet2.sub (A B : Jet2) : Jet2 :=
  Jet2.add A (Jet2.neg B)

/-- Division of a 2-jet by a positive natural number `d`. -/
@[inline] def Jet2.divNat (A : Jet2) (d : Nat) : Jet2 :=
  ⟨DInterval.divNat A.v d, DInterval.divNat A.d d, DInterval.divNat A.dd d⟩

/-- Product rule `(F * G, F' G + F G', F'' G + 2 F' G' + F G'')` on 2-jets. -/
def Jet2.mul (A B : Jet2) : Jet2 :=
  ⟨DInterval.mul A.v B.v,
   DInterval.add (DInterval.mul A.d B.v) (DInterval.mul A.v B.d),
   DInterval.add
     (DInterval.add (DInterval.mul A.dd B.v)
       (DInterval.mulNat 2 (DInterval.mul A.d B.d)))
     (DInterval.mul A.v B.dd)⟩

/-- Squaring 2-jet `(F^2, 2 F F', 2 ((F')^2 + F F''))` preserving nonnegativity of `v`. -/
def Jet2.sq (A : Jet2) : Jet2 :=
  ⟨DInterval.sq A.v,
   DInterval.mulNat 2 (DInterval.mul A.v A.d),
   DInterval.mulNat 2
     (DInterval.add (DInterval.sq A.d) (DInterval.mul A.v A.dd))⟩

/-- `n`-th power 2-jet `(F^n, n F^{n-1} F', n(n-1) F^{n-2} (F')^2 + n F^{n-1} F'')`. -/
def Jet2.pow (A : Jet2) (n : Nat) : Jet2 :=
  if Nat.beq n 0 then Jet2.const (DInterval.ofNat 1)
  else if Nat.beq n 1 then A
  else
    let vn2 := DInterval.pow A.v (Nat.sub n 2)
    let vn1 := DInterval.mul vn2 A.v
    let vn := DInterval.mul vn1 A.v
    let nVn1 := DInterval.mulNat n vn1
    ⟨vn,
     DInterval.mul nVn1 A.d,
     DInterval.add
       (DInterval.mul (DInterval.mulNat (Nat.mul n (Nat.sub n 1)) vn2) (DInterval.sq A.d))
       (DInterval.mul nVn1 A.dd)⟩

/-- Checked reciprocal 2-jet `1 / F` when `J.v` (and `J.v^2`, `J.v^3`) are strictly positive. -/
def Jet2.invPosChecked (J : Jet2) : Option Jet2 :=
  let vSq := DInterval.sq J.v
  let vCube := DInterval.mul vSq J.v
  if J.v.posGuard && vSq.posGuard && vCube.posGuard then
    let invV := DInterval.invPos J.v
    let dI := DInterval.neg (DInterval.divPos J.d vSq)
    let ddI := DInterval.sub
      (DInterval.divPos (DInterval.mulNat 2 (DInterval.sq J.d)) vCube)
      (DInterval.divPos J.dd vSq)
    some ⟨invV, dI, ddI⟩
  else none

/-- Checked quotient 2-jet `A / B`. -/
def Jet2.divPosChecked (A B : Jet2) : Option Jet2 :=
  match Jet2.invPosChecked B with
  | none => none
  | some invB => some (Jet2.mul A invB)

/-- Checked square-root 2-jet `√F` on strictly positive radicands. -/
def Jet2.sqrtChecked (J : Jet2) : Option Jet2 :=
  match DInterval.sqrtCheckedPos J.v with
  | none => none
  | some y =>
    let twoY := DInterval.mulNat 2 y
    let ySq := DInterval.sq y
    let fourY3 := DInterval.mulNat 4 (DInterval.mul ySq y)
    if twoY.posGuard && fourY3.posGuard then
      some ⟨y,
        DInterval.divPos J.d twoY,
        DInterval.sub (DInterval.divPos J.dd twoY)
          (DInterval.divPos (DInterval.sq J.d) fourY3)⟩
    else none

/-- Checked simultaneous `(sin F, cos F)` 2-jets on `F(t) ∈ [0, 7]`. -/
def Jet2.sinCosChecked (J : Jet2) : Option (Jet2 × Jet2) :=
  match DInterval.sinCosChecked J.v with
  | none => none
  | some (s, c) =>
    let jdSq := DInterval.sq J.d
    let sinJ : Jet2 :=
      ⟨s,
       DInterval.mul c J.d,
       DInterval.add (DInterval.mul (DInterval.neg s) jdSq)
         (DInterval.mul c J.dd)⟩
    let cosJ : Jet2 :=
      ⟨c,
       DInterval.mul (DInterval.neg s) J.d,
       DInterval.sub (DInterval.mul (DInterval.neg c) jdSq)
         (DInterval.mul s J.dd)⟩
    some (sinJ, cosJ)

/-- Checked `exp(-F)` 2-jet on `F(t) ∈ [0, 1]`. -/
def Jet2.expNegUnitChecked (J : Jet2) : Option Jet2 :=
  match DInterval.expNegUnitChecked J.v with
  | none => none
  | some e =>
    some ⟨e,
      DInterval.mul (DInterval.neg e) J.d,
      DInterval.mul e (DInterval.sub (DInterval.sq J.d) J.dd)⟩

/-- Computable `2^k` using `Nat.mul`. -/
def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul 2 (pow2Nat k)

/-- Outward interval for `(-1)^k * (1 / (2k)! - 1 / (2^k * k!))`. -/
def cosSubGaussianCoefI (k : Nat) : DInterval :=
  let c1 := DInterval.ofURat ⟨1, factNat (Nat.mul 2 k)⟩
  let c2 := DInterval.ofURat ⟨1, Nat.mul (pow2Nat k) (factNat k)⟩
  let diff := DInterval.sub c1 c2
  if Nat.beq (Nat.mod k 2) 0 then diff else DInterval.neg diff

/-- Pre-evaluated `cosSubGaussianCoefI k` table for `k = 2, ..., 10`. -/
def cosSubGaussianCoefVal : Nat → DInterval
  | 2 => ⟨⟨true, 96076792050570582⟩, ⟨true, 96076792050570581⟩⟩
  | 3 => ⟨⟨false, 22417918145133135⟩, ⟨false, 22417918145133137⟩⟩
  | 4 => ⟨⟨true, 2973805468231947⟩, ⟨true, 2973805468231945⟩⟩
  | 5 => ⟨⟨false, 299922260898606⟩, ⟨false, 299922260898608⟩⟩
  | 6 => ⟨⟨true, 25017591003630⟩, ⟨true, 25017591003628⟩⟩
  | 7 => ⟨⟨false, 1787129484404⟩, ⟨false, 1787129484406⟩⟩
  | 8 => ⟨⟨true, 111696364227⟩, ⟨true, 111696364225⟩⟩
  | 9 => ⟨⟨false, 6205356448⟩, ⟨false, 6205356450⟩⟩
  | 10 => ⟨⟨true, 310267832⟩, ⟨true, 310267830⟩⟩
  | k => cosSubGaussianCoefI k

/-- Horner evaluator `((...((c_10 * u2 + c_9) * u2 + c_8)...) * u2 + c_{10 - m})` for `m ≤ 8`. -/
def cosSubGaussianHornerAux (u2Jet : Jet2) : Nat → Jet2
  | 0 => Jet2.const (cosSubGaussianCoefVal 10)
  | k + 1 =>
    Jet2.add (Jet2.mul (cosSubGaussianHornerAux u2Jet k) u2Jet)
      (Jet2.const (cosSubGaussianCoefVal (Nat.sub 9 k)))

/-- Scalar Horner evaluator on `DInterval` for midpoint evaluations. -/
def cosSubGaussianHornerDIAux (u2 : DInterval) : Nat → DInterval
  | 0 => cosSubGaussianCoefVal 10
  | k + 1 =>
    DInterval.add (DInterval.mul (cosSubGaussianHornerDIAux u2 k) u2)
      (cosSubGaussianCoefVal (Nat.sub 9 k))

/-- Checked degree-20 Taylor 2-jet of `t ↦ cos(c * t) - exp(-(c * t)^2 / 2)` on `[a, b]`
together with the `u^{-3}`-divided enclosure of `2 * (cos(c * t) - exp(-(c * t)^2 / 2)) / (c * t)^3`
for `0 ≤ c * a ≤ c * b ≤ 1`, evaluated in factored Horner form `u^4 * P(u^2)`. -/
def Jet2.cosSubGaussianChecked (a b c : URat) : Option (Jet2 × DInterval) :=
  let ac : URat := ⟨Nat.mul a.num c.num, Nat.mul a.den c.den⟩
  let bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
  if a.valid && b.valid && c.valid && URat.leVal a b &&
      URat.leVal ac ⟨1, 1⟩ && URat.leVal bc ⟨1, 1⟩ then
    let uJet := Jet2.scaleVar a b c
    let u2Jet := Jet2.sq uJet
    let pJet := cosSubGaussianHornerAux u2Jet 8
    let polyJet := Jet2.mul (Jet2.sq u2Jet) pJet
    let cI := DInterval.ofURat c
    let uMaxI := DInterval.ofURat bc
    let denom : Nat := 81749606400
    let uMax19 := DInterval.pow uMaxI 19
    let uMax20 := DInterval.mul uMax19 uMaxI
    let uMax21 := DInterval.mul uMax20 uMaxI
    let uMax22 := DInterval.mul uMax21 uMaxI
    let e0 := (DInterval.divNat (DInterval.mulNat 2 uMax22) denom).hi
    let e1 := (DInterval.divNat (DInterval.mulNat 44 (DInterval.mul cI uMax21)) denom).hi
    let e2 := (DInterval.divNat (DInterval.mulNat 924 (DInterval.mul (DInterval.sq cI) uMax20)) denom).hi
    let remJet : Jet2 := ⟨⟨SInt.negate e0, e0⟩, ⟨SInt.negate e1, e1⟩, ⟨SInt.negate e2, e2⟩⟩
    let dJet := Jet2.add polyJet remJet
    let divPolyI := DInterval.mulNat 2 (DInterval.mul uJet.v pJet.v)
    let eDiv := (DInterval.divNat (DInterval.mulNat 4 uMax19) denom).hi
    let ordI := DInterval.add divPolyI ⟨SInt.negate eDiv, eDiv⟩
    some (dJet, ordI)
  else none

/-- Scalar midpoint outward enclosure of `cos(c * mid) - exp(-(c * mid)^2 / 2)` for `c * mid ≤ 1`. -/
def DInterval.cosSubGaussianMidChecked (mid c : URat) : Option DInterval :=
  let mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
  if mid.valid && c.valid && URat.leVal mc ⟨1, 1⟩ then
    let uI := DInterval.ofURat mc
    let u2 := DInterval.sq uI
    let u4 := DInterval.sq u2
    let pI := cosSubGaussianHornerDIAux u2 8
    let polyI := DInterval.mul u4 pI
    let denom : Nat := 81749606400
    let e0 := (DInterval.divNat (DInterval.mulNat 2 (DInterval.pow uI 22)) denom).hi
    some (DInterval.add polyI ⟨SInt.negate e0, e0⟩)
  else none

/-- Checked 2-jet of the cotangent surplus majorant `x / (3 * (1 - x^2 / 6))` on `[0, 1]`. -/
def Jet2.cotDefChecked (X : Jet2) : Option Jet2 :=
  if X.v.nonnegGuard && SInt.ble X.v.hi (DInterval.ofNat 1).hi then
    let denom := Jet2.mul (Jet2.const (DInterval.ofNat 3))
      (Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.divNat (Jet2.sq X) 6))
    Jet2.divPosChecked X denom
  else none

/-- Scalar outward enclosure of `cotDefReal x = x / (3 * (1 - x^2 / 6))` on `[0, 1]`. -/
def DInterval.cotDefChecked (x : DInterval) : Option DInterval :=
  if x.nonnegGuard && SInt.ble x.hi (DInterval.ofNat 1).hi then
    let denom := DInterval.mul (DInterval.ofNat 3)
      (DInterval.sub (DInterval.ofNat 1) (DInterval.divNat (DInterval.sq x) 6))
    if denom.posGuard then some (DInterval.divPos x denom) else none
  else none

/-- Checked whole-panel `‖prawitzKernelK2 t‖` 2-jet builder on `[a, b] ⊂ (0, 1)`. -/
def Jet2.kernelModeChecked (a b : URat) (mode : KernelMode) : Option Jet2 :=
  if a.pos && URat.ltVal b ⟨1, 1⟩ && URat.leVal a b then
    let tJet := Jet2.var a b
    let oneJet := Jet2.const (DInterval.ofNat 1)
    let rJet := Jet2.sub oneJet tJet
    let piJet := Jet2.const DInterval.pi
    match mode with
    | .exact =>
      match Jet2.sinCosChecked (Jet2.mul piJet tJet) with
      | none => none
      | some (sJet, cJet) =>
        match Jet2.divPosChecked (Jet2.mul rJet cJet) sJet with
        | none => none
        | some quotJet =>
          let kJet := Jet2.add quotJet (Jet2.const DInterval.invPiVal)
          Jet2.sqrtChecked (Jet2.add (Jet2.sq rJet) (Jet2.sq kJet))
    | .upper =>
      if URat.leVal ⟨3, 4⟩ a then
        match Jet2.cotDefChecked (Jet2.mul piJet rJet) with
        | none => none
        | some cotJet =>
          match Jet2.sqrtChecked (Jet2.add oneJet (Jet2.sq cotJet)) with
          | none => none
          | some sqJet => some (Jet2.mul rJet sqJet)
      else none
  else none

/-- Scalar midpoint outward enclosure of `kernelModeMajorant mode mid` on `(0, 1)`. -/
def DInterval.kernelModeMidChecked (mid : URat) (mode : KernelMode) : Option DInterval :=
  if mid.pos && URat.ltVal mid ⟨1, 1⟩ then
    let tI := DInterval.ofURat mid
    let oneI := DInterval.ofNat 1
    let rI := DInterval.sub oneI tI
    match mode with
    | .exact =>
      match DInterval.sinCosChecked (DInterval.mul DInterval.pi tI) with
      | none => none
      | some (sI, cI) =>
        if sI.posGuard then
          let kI := DInterval.add (DInterval.divPos (DInterval.mul rI cI) sI) DInterval.invPiVal
          DInterval.sqrtCheckedPos (DInterval.add (DInterval.sq rI) (DInterval.sq kI))
        else none
    | .upper =>
      if URat.leVal ⟨3, 4⟩ mid then
        match DInterval.cotDefChecked (DInterval.mul DInterval.pi rI) with
        | none => none
        | some cotI =>
          match DInterval.sqrtCheckedPos (DInterval.add oneI (DInterval.sq cotI)) with
          | none => none
          | some sqI => some (DInterval.mul rI sqI)
      else none
  else none

/-- Checked whole-panel `‖prawitzKernelK2 t - I / (π t)‖` 2-jet builder on `[a, b] ⊂ (0, 1)`. -/
def Jet2.kernelNormalCorrChecked (a b : URat) : Option Jet2 :=
  if a.pos && URat.ltVal b ⟨1, 1⟩ && URat.leVal a b then
    let tJet := Jet2.var a b
    let oneJet := Jet2.const (DInterval.ofNat 1)
    let rJet := Jet2.sub oneJet tJet
    match Jet2.cotDefChecked (Jet2.mul (Jet2.const DInterval.pi) tJet) with
    | none => none
    | some cotJet =>
      match Jet2.sqrtChecked (Jet2.add oneJet (Jet2.sq cotJet)) with
      | none => none
      | some sqJet => some (Jet2.mul rJet sqJet)
  else none

/-- Scalar midpoint outward enclosure of `kernelNormalCorrMajorant mid` on `(0, 1)`. -/
def DInterval.kernelNormalCorrMidChecked (mid : URat) : Option DInterval :=
  if mid.pos && URat.ltVal mid ⟨1, 1⟩ then
    let tI := DInterval.ofURat mid
    let oneI := DInterval.ofNat 1
    let rI := DInterval.sub oneI tI
    match DInterval.cotDefChecked (DInterval.mul DInterval.pi tI) with
    | none => none
    | some cotI =>
      match DInterval.sqrtCheckedPos (DInterval.add oneI (DInterval.sq cotI)) with
      | none => none
      | some sqI => some (DInterval.mul rI sqI)
  else none

/-- Checked outward upper bound for `prawitzEndpointL n rhoHi.toReal c.toReal eps.toReal`,
certifying `Real.pi * eps.toReal ≤ 1`. -/
def endpointLUpperChecked (n : Nat) (rhoHi c eps : URat) : Option SInt :=
  let piI := DInterval.pi
  let epsI := DInterval.ofURat eps
  let piMulEps := DInterval.mul piI epsI
  let threePi := DInterval.mul (DInterval.ofNat 3) piI
  let fourPi := DInterval.mul (DInterval.ofNat 4) piI
  if rhoHi.valid && c.valid && eps.valid &&
      SInt.ble piMulEps.hi (DInterval.ofNat 1).hi &&
      threePi.posGuard && fourPi.posGuard then
    let rI := DInterval.ofURat rhoHi
    let cI := DInterval.ofURat c
    let term1a := DInterval.divNat (DInterval.pow epsI 4) 4
    let term1b := DInterval.divPos (DInterval.pow epsI 3) threePi
    let part1 := DInterval.mul
      (DInterval.divNat (DInterval.mul rI (DInterval.pow cI 3)) 6)
      (DInterval.add term1a term1b)
    let term2a := DInterval.divNat (DInterval.pow epsI 5) 5
    let term2b := DInterval.divPos (DInterval.pow epsI 4) fourPi
    let part2 := DInterval.mul
      (DInterval.divNat (DInterval.pow cI 4) 8)
      (DInterval.add term2a term2b)
    let res := DInterval.mul (DInterval.ofNat n) (DInterval.add part1 part2)
    res.hi.letForce fun hi => some hi
  else none

/-- Checked outward upper bound for `prawitzEndpointN eps.toReal`. -/
def endpointNUpperChecked (eps : URat) : Option SInt :=
  let piI := DInterval.pi
  let epsI := DInterval.ofURat eps
  let piMulEps := DInterval.mul piI epsI
  if eps.valid && SInt.ble piMulEps.hi (DInterval.ofNat 1).hi then
    let res := DInterval.add epsI
      (DInterval.divNat (DInterval.mul piI (DInterval.sq epsI)) 2)
    res.hi.letForce fun hi => some hi
  else none

/-- Checked outward upper bound for `prawitzEndpointH eps.toReal`. -/
def endpointHUpperChecked (eps : URat) : Option SInt :=
  let piI := DInterval.pi
  let epsI := DInterval.ofURat eps
  let piMulEps := DInterval.mul piI epsI
  if eps.valid && SInt.ble piMulEps.hi (DInterval.ofNat 1).hi then
    let res := DInterval.add
      (DInterval.divNat (DInterval.sq epsI) 2)
      (DInterval.divNat (DInterval.mul piI (DInterval.pow epsI 3)) 3)
    res.hi.letForce fun hi => some hi
  else none

/-- Checked outward upper bound for the sharpened Gaussian tail
`(Real.exp (-a) * (1 / a - 1 / (a + 1)^2)) / (2 * Real.pi)` at `a = n * c^2 * tau^2 / 2`. -/
def sharpenedTailUpperChecked (n : Nat) (c tau : URat) : Option SInt :=
  if Nat.ble 1 n && c.pos && tau.pos then
    let uI := DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩
    let halfSq := DInterval.divNat (DInterval.sq uI) 2
    match DInterval.expNegUnitChecked halfSq with
    | none => none
    | some e1 =>
      (DInterval.pow e1 n).letForce fun expNegA =>
        let aI := DInterval.mul (DInterval.ofNat n) halfSq
        let aPlus1Sq := DInterval.sq (DInterval.add aI (DInterval.ofNat 1))
        let twoPi := DInterval.mul (DInterval.ofNat 2) DInterval.pi
        if aI.posGuard && aPlus1Sq.posGuard && twoPi.posGuard then
          let bracket := DInterval.sub (DInterval.invPos aI) (DInterval.invPos aPlus1Sq)
          let res := DInterval.divPos (DInterval.mul expNegA bracket) twoPi
          res.hi.letForce fun hi => some hi
        else none
  else none

/-! ## 2. Real Soundness Proofs -/

noncomputable section

open MeasureTheory Set
open scoped Real

/-- Real cotangent-surplus majorant `x / (3 * (1 - x^2 / 6))` on `[0, 1]`. -/
def cotDefReal (x : ℝ) : ℝ :=
  x / (3 * (1 - x ^ 2 / 6))

/-- Concrete smooth majorant of `‖prawitzKernelK2 t‖` enclosed by `Jet2.kernelModeChecked`
(independent of panel endpoints `a, b`, so full-panel and midpoint `Jet2` evaluations
enclose the exact same real function). -/
def kernelModeMajorant (mode : KernelMode) (t : ℝ) : ℝ :=
  match mode with
  | .exact =>
    Real.sqrt ((1 - t) ^ 2 +
      (((1 - t) * Real.cos (Real.pi * t)) / Real.sin (Real.pi * t) + 1 / Real.pi) ^ 2)
  | .upper =>
    (1 - t) * Real.sqrt (1 + cotDefReal (Real.pi * (1 - t)) ^ 2)

/-- Concrete smooth majorant of `‖prawitzKernelK2 t - I / (π t)‖` enclosed by
`Jet2.kernelNormalCorrChecked` (independent of panel endpoints `a, b`). -/
def kernelNormalCorrMajorant (t : ℝ) : ℝ :=
  (1 - t) * Real.sqrt (1 + cotDefReal (Real.pi * t) ^ 2)

/-! ### 2.1 `URat` and `SInt` Soundness -/

private theorem nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

private theorem nat_ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

private theorem nat_div_def (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_mod_def (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl

private theorem le_mul_cdiv_nat (n d : Nat) (hd : 1 ≤ d) :
    n ≤ d * ((n + (d - 1)) / d) := by
  have hdiv := Nat.div_add_mod (n + (d - 1)) d
  have hmod := Nat.mod_lt (n + (d - 1)) (by omega : 0 < d)
  generalize d * ((n + (d - 1)) / d) = m at hdiv ⊢
  generalize (n + (d - 1)) % d = r at hdiv hmod
  omega

private theorem option_ite_some {α : Type*} {cond : Bool} {v out : α}
    (h : (if cond then some v else none) = some out) :
    cond = true ∧ v = out := by
  cases cond
  · simp at h
  · simpa using h

private theorem option_ite_bind_some {α : Type*} {cond : Bool} {opt : Option α} {out : α}
    (h : (if cond then opt else none) = some out) :
    cond = true ∧ opt = some out := by
  cases cond
  · simp at h
  · simpa using h

@[simp] theorem SInt.letForce_eq {α : Type} (s : SInt) (k : SInt → α) :
    s.letForce k = k s := rfl

@[simp] theorem DInterval.letForce_eq {α : Type} (I : DInterval) (k : DInterval → α) :
    I.letForce k = k I := rfl

@[simp] theorem Jet2.letForce_eq {α : Type} (J : Jet2) (k : Jet2 → α) :
    J.letForce k = k J := rfl

theorem URat.valid_of_pos {q : URat} (hq : q.pos = true) : q.valid = true := by
  unfold URat.pos URat.valid at *
  rw [Bool.and_eq_true] at hq
  exact hq.2

theorem URat.valid_of_ltVal_one {q : URat} (hq : URat.ltVal q ⟨1, 1⟩ = true) :
    q.valid = true := by
  unfold URat.ltVal at hq
  unfold URat.valid
  have h : q.num * 1 + 1 ≤ 1 * q.den := Nat.le_of_ble_eq_true hq
  exact Nat.ble_eq_true_of_le (by omega)

@[simp]
theorem SInt.toInt_zero : SInt.zero.toInt = 0 := rfl

@[simp]
theorem SInt.toReal_zero : SInt.zero.toReal = 0 := by
  simp [SInt.toReal]

@[simp]
theorem SInt.toInt_ofNatUnscaled (n : Nat) :
    (SInt.ofNatUnscaled n).toInt = (n : ℤ) := rfl

theorem SInt.toInt_negate (a : SInt) : (SInt.negate a).toInt = -a.toInt := by
  cases a with
  | mk neg mag =>
    cases neg <;> simp [SInt.negate, SInt.toInt]

@[simp]
theorem SInt.toReal_negate (a : SInt) : (SInt.negate a).toReal = -a.toReal := by
  unfold SInt.toReal
  rw [SInt.toInt_negate, Int.cast_neg, neg_div]

theorem SInt.toInt_add (a b : SInt) : (SInt.add a b).toInt = a.toInt + b.toInt := by
  cases a with
  | mk an am =>
    cases b with
    | mk bn bm =>
      unfold SInt.add
      cases an <;> cases bn <;> simp only [nat_add_def, nat_sub_def]
      · simp [SInt.toInt]
      · by_cases hle : bm ≤ am
        · rw [Nat.ble_eq_true_of_le hle]; simp [SInt.toInt]; omega
        · rw [nat_ble_false (by omega)]; simp [SInt.toInt]; omega
      · by_cases hle : am ≤ bm
        · rw [Nat.ble_eq_true_of_le hle]; simp [SInt.toInt]; omega
        · rw [nat_ble_false (by omega)]; simp [SInt.toInt]; omega
      · simp [SInt.toInt]; omega

@[simp]
theorem SInt.toReal_add (a b : SInt) : (SInt.add a b).toReal = a.toReal + b.toReal := by
  unfold SInt.toReal
  rw [SInt.toInt_add, Int.cast_add, add_div]

theorem SInt.toInt_sub (a b : SInt) : (SInt.sub a b).toInt = a.toInt - b.toInt := by
  unfold SInt.sub
  rw [SInt.toInt_add, SInt.toInt_negate, sub_eq_add_neg]

@[simp]
theorem SInt.toReal_sub (a b : SInt) : (SInt.sub a b).toReal = a.toReal - b.toReal := by
  unfold SInt.sub
  rw [SInt.toReal_add, SInt.toReal_negate, sub_eq_add_neg]

theorem SInt.toInt_mulUnscaled (a b : SInt) :
    (SInt.mulUnscaled a b).toInt = a.toInt * b.toInt := by
  cases a with
  | mk an am =>
    cases b with
    | mk bn bm =>
      unfold SInt.mulUnscaled
      simp only [nat_mul_def]
      by_cases h0 : am * bm = 0
      · simp only [nat_beq_true h0, ↓reduceIte]
        rcases mul_eq_zero.mp h0 with rfl | rfl <;> simp [SInt.toInt]
      · simp only [nat_beq_false h0, Bool.false_eq_true, ↓reduceIte]
        cases an <;> cases bn <;> simp [SInt.toInt]

theorem SInt.ble_iff_toInt_le (a b : SInt) :
    SInt.ble a b = true ↔ a.toInt ≤ b.toInt := by
  cases a with
  | mk an am =>
    cases b with
    | mk bn bm =>
      unfold SInt.ble SInt.toInt
      by_cases h0 : am = 0 ∧ bm = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp
      · have hcond : (Nat.beq am 0 && Nat.beq bm 0) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases ha0 : am = 0
          · right; exact nat_beq_false fun hb0 => h0 ⟨ha0, hb0⟩
          · left; exact nat_beq_false ha0
        rw [hcond]
        cases an <;> cases bn <;> simp [Nat.ble_eq]
        all_goals omega

theorem SInt.ble_eq_false_iff_toInt_lt (a b : SInt) :
    SInt.ble a b = false ↔ b.toInt < a.toInt := by
  rw [← Bool.not_eq_true, SInt.ble_iff_toInt_le, not_le]

theorem SInt.ble_iff_toReal_le (a b : SInt) :
    SInt.ble a b = true ↔ a.toReal ≤ b.toReal := by
  rw [SInt.ble_iff_toInt_le]
  unfold SInt.toReal
  rw [div_le_div_iff_of_pos_right prawitzGridScale_pos]
  exact Int.cast_le.symm

theorem SInt.blt_iff_toInt_lt (a b : SInt) :
    SInt.blt a b = true ↔ a.toInt < b.toInt := by
  unfold SInt.blt
  rw [Bool.not_eq_true', SInt.ble_eq_false_iff_toInt_lt]

theorem SInt.blt_iff_toReal_lt (a b : SInt) :
    SInt.blt a b = true ↔ a.toReal < b.toReal := by
  rw [SInt.blt_iff_toInt_lt]
  unfold SInt.toReal
  rw [div_lt_div_iff_of_pos_right prawitzGridScale_pos]
  exact Int.cast_lt.symm

theorem SInt.toInt_fdivNat_mul_le (a : SInt) {d : Nat} (hd : 1 ≤ d) :
    (SInt.fdivNat a d).toInt * (d : ℤ) ≤ a.toInt := by
  cases a with
  | mk an am =>
    unfold SInt.fdivNat natDivCeil SInt.toInt
    cases an
    · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def]
      exact_mod_cast Nat.div_mul_le_self am d
    · simp only [↓reduceIte, nat_add_def, nat_sub_def, nat_div_def]
      set q := (am + (d - 1)) / d
      have hle : am ≤ d * q := le_mul_cdiv_nat am d hd
      have hle_z : (am : ℤ) ≤ (q : ℤ) * (d : ℤ) := by
        rw [mul_comm]; exact_mod_cast hle
      linarith

theorem SInt.toInt_fdivNat_le (a : SInt) {d : Nat} (hd : 1 ≤ d) :
    ((SInt.fdivNat a d).toInt : ℝ) ≤ (a.toInt : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [le_div_iff₀ hd_pos]
  exact_mod_cast SInt.toInt_fdivNat_mul_le a hd

theorem SInt.toReal_fdivNat_le (a : SInt) {d : Nat} (hd : 1 ≤ d) :
    (SInt.fdivNat a d).toReal ≤ a.toReal / (d : ℝ) := by
  unfold SInt.toReal
  rw [div_div, mul_comm (prawitzGridScale : ℝ) (d : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (SInt.toInt_fdivNat_le a hd) prawitzGridScale_pos.le

private theorem cdivNat_eq_negate_fdivNat (a : SInt) (d : Nat) :
    SInt.cdivNat a d = SInt.negate (SInt.fdivNat (SInt.negate a) d) := by
  cases a with
  | mk neg mag => cases neg <;> rfl

theorem SInt.le_toInt_cdivNat (a : SInt) {d : Nat} (hd : 1 ≤ d) :
    (a.toInt : ℝ) / (d : ℝ) ≤ ((SInt.cdivNat a d).toInt : ℝ) := by
  rw [cdivNat_eq_negate_fdivNat, SInt.toInt_negate, Int.cast_neg]
  have h := SInt.toInt_fdivNat_le (SInt.negate a) hd
  rw [SInt.toInt_negate, Int.cast_neg, neg_div] at h
  linarith

theorem SInt.le_toReal_cdivNat (a : SInt) {d : Nat} (hd : 1 ≤ d) :
    a.toReal / (d : ℝ) ≤ (SInt.cdivNat a d).toReal := by
  rw [cdivNat_eq_negate_fdivNat, SInt.toReal_negate]
  have h := SInt.toReal_fdivNat_le (SInt.negate a) hd
  rw [SInt.toReal_negate, neg_div] at h
  linarith

private theorem toReal_sint_mulNat (k : Nat) (s : SInt) :
    (⟨s.neg, Nat.mul k s.mag⟩ : SInt).toReal = (k : ℝ) * s.toReal := by
  cases s with
  | mk neg mag =>
    cases neg <;> {
      unfold SInt.toReal SInt.toInt
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def]
      push_cast; ring
    }

@[simp]
theorem SInt.toReal_min (a b : SInt) :
    (SInt.min a b).toReal = Min.min a.toReal b.toReal := by
  unfold SInt.min
  by_cases h : SInt.ble a b = true
  · rw [h]; simp only [↓reduceIte]
    exact (min_eq_left ((SInt.ble_iff_toReal_le a b).mp h)).symm
  · have hf : SInt.ble a b = false := Bool.eq_false_iff.mpr h
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : b.toReal ≤ a.toReal := by
      have hlt := (SInt.ble_eq_false_iff_toInt_lt a b).mp hf
      exact (SInt.ble_iff_toReal_le b a).mp ((SInt.ble_iff_toInt_le b a).mpr hlt.le)
    exact (min_eq_right hle).symm

@[simp]
theorem SInt.toReal_max (a b : SInt) :
    (SInt.max a b).toReal = Max.max a.toReal b.toReal := by
  unfold SInt.max
  by_cases h : SInt.ble a b = true
  · rw [h]; simp only [↓reduceIte]
    exact (max_eq_right ((SInt.ble_iff_toReal_le a b).mp h)).symm
  · have hf : SInt.ble a b = false := Bool.eq_false_iff.mpr h
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : b.toReal ≤ a.toReal := by
      have hlt := (SInt.ble_eq_false_iff_toInt_lt a b).mp hf
      exact (SInt.ble_iff_toReal_le b a).mp ((SInt.ble_iff_toInt_le b a).mpr hlt.le)
    exact (max_eq_left hle).symm

@[simp]
theorem SInt.toReal_maxZero (a : SInt) :
    (SInt.maxZero a).toReal = Max.max (0 : ℝ) a.toReal := by
  cases a with
  | mk an am =>
    unfold SInt.maxZero
    cases an
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ (SInt.mk false am).toReal := by
        unfold SInt.toReal SInt.toInt
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
        positivity
      exact (max_eq_right hnn).symm
    · simp only [↓reduceIte, SInt.toReal_zero]
      have hnp : (SInt.mk true am).toReal ≤ 0 := by
        unfold SInt.toReal SInt.toInt
        simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg am))
          prawitzGridScale_pos.le
      exact (max_eq_left hnp).symm

/-! ### 2.2 `DInterval` Algebraic Soundness -/

theorem DInterval.lo_le_of_mem {I : DInterval} {x : ℝ} (h : I.mem x) :
    I.lo.toReal ≤ x := h.1

theorem DInterval.le_hi_of_mem {I : DInterval} {x : ℝ} (h : I.mem x) :
    x ≤ I.hi.toReal := h.2

theorem DInterval.mem_zero : DInterval.zero.mem 0 := by
  simp [DInterval.zero, DInterval.mem]

theorem DInterval.toReal_ofNat_lo (k : Nat) :
    (DInterval.ofNat k).lo.toReal = (k : ℝ) := by
  unfold DInterval.ofNat SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def]
  push_cast
  exact mul_div_cancel_left₀ (k : ℝ) prawitzGridScale_pos.ne'

theorem DInterval.toReal_ofNat_hi (k : Nat) :
    (DInterval.ofNat k).hi.toReal = (k : ℝ) :=
  DInterval.toReal_ofNat_lo k

theorem DInterval.mem_ofNat (k : Nat) : (DInterval.ofNat k).mem (k : ℝ) :=
  ⟨(DInterval.toReal_ofNat_lo k).le, (DInterval.toReal_ofNat_hi k).ge⟩

theorem DInterval.mem_ofURat {q : URat} (hq : q.valid = true) :
    (DInterval.ofURat q).mem q.toReal := by
  unfold URat.valid at hq
  have hd : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := q.den_pos_of_valid (Nat.ble_eq_true_of_le hd)
  have hG_pos : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  unfold DInterval.ofURat DInterval.mem SInt.toReal SInt.toInt URat.toReal
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_div_def, nat_add_def,
    nat_sub_def, Int.cast_natCast]
  rw [Nat.mul_comm prawitzGridScale q.num, Nat.add_comm (q.den - 1) (q.num * prawitzGridScale)]
  set pg := q.num * prawitzGridScale
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hG_pos hd_pos]
    have hnat : pg / q.den * q.den ≤ pg := Nat.div_mul_le_self pg q.den
    have hreal : ((pg / q.den : Nat) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (prawitzGridScale : ℝ) := by
      exact_mod_cast hnat
    linarith
  · rw [div_le_div_iff₀ hd_pos hG_pos]
    set c := (pg + (q.den - 1)) / q.den
    have hnat : pg ≤ q.den * c := le_mul_cdiv_nat pg q.den hd
    have hreal : (q.num : ℝ) * (prawitzGridScale : ℝ) ≤ (q.den : ℝ) * (c : ℝ) := by
      exact_mod_cast hnat
    linarith

theorem DInterval.mem_hullURat {qL qR : URat} {x : ℝ}
    (hqL : qL.valid = true) (hqR : qR.valid = true)
    (hx : x ∈ Set.Icc qL.toReal qR.toReal) :
    (DInterval.hullURat qL qR).mem x := by
  exact ⟨(DInterval.mem_ofURat hqL).1.trans hx.1, hx.2.trans (DInterval.mem_ofURat hqR).2⟩

theorem DInterval.posGuard_iff (a : DInterval) :
    a.posGuard = true ↔ 0 < a.lo.toReal := by
  unfold DInterval.posGuard
  rw [SInt.blt_iff_toReal_lt, SInt.toReal_zero]

theorem DInterval.pos_of_posGuard {a : DInterval} {x : ℝ}
    (hg : a.posGuard = true) (hx : a.mem x) : 0 < x :=
  ((DInterval.posGuard_iff a).mp hg).trans_le hx.1

theorem DInterval.nonnegGuard_iff (a : DInterval) :
    a.nonnegGuard = true ↔ 0 ≤ a.lo.toReal := by
  unfold DInterval.nonnegGuard
  rw [SInt.ble_iff_toReal_le, SInt.toReal_zero]

theorem DInterval.nonneg_of_nonnegGuard {a : DInterval} {x : ℝ}
    (hg : a.nonnegGuard = true) (hx : a.mem x) : 0 ≤ x :=
  ((DInterval.nonnegGuard_iff a).mp hg).trans hx.1

theorem DInterval.mem_add {a b : DInterval} {x y : ℝ}
    (ha : a.mem x) (hb : b.mem y) : (DInterval.add a b).mem (x + y) := by
  unfold DInterval.add DInterval.mem
  rw [SInt.toReal_add, SInt.toReal_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem DInterval.mem_neg {a : DInterval} {x : ℝ}
    (ha : a.mem x) : (DInterval.neg a).mem (-x) := by
  unfold DInterval.neg DInterval.mem
  rw [SInt.toReal_negate, SInt.toReal_negate]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

theorem DInterval.mem_sub {a b : DInterval} {x y : ℝ}
    (ha : a.mem x) (hb : b.mem y) : (DInterval.sub a b).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact DInterval.mem_add ha (DInterval.mem_neg hb)

theorem DInterval.mem_divNat {a : DInterval} {x : ℝ} {d : Nat}
    (ha : a.mem x) (hd : 1 ≤ d) : (DInterval.divNat a d).mem (x / (d : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  unfold DInterval.divNat DInterval.mem
  exact ⟨(SInt.toReal_fdivNat_le a.lo hd).trans (div_le_div_of_nonneg_right ha.1 hd0),
    (div_le_div_of_nonneg_right ha.2 hd0).trans (SInt.le_toReal_cdivNat a.hi hd)⟩

theorem DInterval.mem_mulNat (k : Nat) {a : DInterval} {x : ℝ}
    (ha : a.mem x) : (DInterval.mulNat k a).mem ((k : ℝ) * x) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold DInterval.mulNat DInterval.mem
  rw [toReal_sint_mulNat, toReal_sint_mulNat]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 hk0, mul_le_mul_of_nonneg_left ha.2 hk0⟩

private theorem toReal_sint_false (m : Nat) :
    (⟨false, m⟩ : SInt).toReal = (m : ℝ) / (prawitzGridScale : ℝ) := by
  unfold SInt.toReal SInt.toInt; simp

private theorem toReal_sint_true (m : Nat) :
    (⟨true, m⟩ : SInt).toReal = -((m : ℝ) / (prawitzGridScale : ℝ)) := by
  unfold SInt.toReal SInt.toInt; simp [neg_div]

private theorem scaleFloor_mul_le (p q : Nat) :
    (⟨false, scaleFloor (Nat.mul p q)⟩ : SInt).toReal ≤
      ((p : ℝ) / (prawitzGridScale : ℝ)) * ((q : ℝ) / (prawitzGridScale : ℝ)) := by
  have hf : (⟨false, scaleFloor (Nat.mul p q)⟩ : SInt) =
      SInt.fdivNat ⟨false, Nat.mul p q⟩ prawitzGridScale := rfl
  rw [hf]
  refine (SInt.toReal_fdivNat_le _ prawitzGridScale_pos_nat).trans ?_
  unfold SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def]
  push_cast
  exact le_of_eq (by ring)

private theorem le_scaleCeil_of_mul_le {p q m : Nat} (hm : p * q ≤ m) :
    ((p : ℝ) / (prawitzGridScale : ℝ)) * ((q : ℝ) / (prawitzGridScale : ℝ)) ≤
      (⟨false, scaleCeil m⟩ : SInt).toReal := by
  have hc : (⟨false, scaleCeil m⟩ : SInt) =
      SInt.cdivNat ⟨false, m⟩ prawitzGridScale := rfl
  rw [hc]
  refine (?_ : _ ≤ (⟨false, m⟩ : SInt).toReal / (prawitzGridScale : ℝ)).trans
    (SInt.le_toReal_cdivNat _ prawitzGridScale_pos_nat)
  unfold SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm_r : (p : ℝ) * (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    ((p : ℝ) / (prawitzGridScale : ℝ)) * ((q : ℝ) / (prawitzGridScale : ℝ)) =
        ((p : ℝ) * (q : ℝ)) / ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) := by ring
    _ ≤ (m : ℝ) / ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) :=
      div_le_div_of_nonneg_right hm_r (by positivity)
    _ = ((m : Nat) : ℝ) / (prawitzGridScale : ℝ) / (prawitzGridScale : ℝ) := by ring

private theorem neg_scaleCeil_of_mul_le {p q m : Nat} (hm : p * q ≤ m) :
    (⟨true, scaleCeil m⟩ : SInt).toReal ≤
      -(((p : ℝ) / (prawitzGridScale : ℝ)) * ((q : ℝ) / (prawitzGridScale : ℝ))) := by
  have hn : (⟨true, scaleCeil m⟩ : SInt) = SInt.negate ⟨false, scaleCeil m⟩ := rfl
  rw [hn, SInt.toReal_negate]
  exact neg_le_neg (le_scaleCeil_of_mul_le hm)

private theorem le_neg_scaleFloor_mul (p q : Nat) :
    -(((p : ℝ) / (prawitzGridScale : ℝ)) * ((q : ℝ) / (prawitzGridScale : ℝ))) ≤
      (⟨true, scaleFloor (Nat.mul p q)⟩ : SInt).toReal := by
  have hn : (⟨true, scaleFloor (Nat.mul p q)⟩ : SInt) =
      SInt.negate ⟨false, scaleFloor (Nat.mul p q)⟩ := rfl
  rw [hn, SInt.toReal_negate]
  exact neg_le_neg (scaleFloor_mul_le p q)

theorem DInterval.mem_mul {a b : DInterval} {x y : ℝ}
    (ha : a.mem x) (hb : b.mem y) : (DInterval.mul a b).mem (x * y) := by
  rcases a with ⟨⟨anL, alo⟩, ⟨anH, ahi⟩⟩
  rcases b with ⟨⟨bnL, blo⟩, ⟨bnH, bhi⟩⟩
  unfold DInterval.mem at ha hb
  have hAlo : 0 ≤ (alo : ℝ) / (prawitzGridScale : ℝ) := by positivity
  have hAhi : 0 ≤ (ahi : ℝ) / (prawitzGridScale : ℝ) := by positivity
  have hBlo : 0 ≤ (blo : ℝ) / (prawitzGridScale : ℝ) := by positivity
  have hBhi : 0 ≤ (bhi : ℝ) / (prawitzGridScale : ℝ) := by positivity
  cases anL <;> cases anH <;> cases bnL <;> cases bnH <;>
    simp only [toReal_sint_false, toReal_sint_true] at ha hb <;>
    unfold DInterval.mul
  · -- F, F, F, F
    exact ⟨(scaleFloor_mul_le alo blo).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := ahi) (q := bhi) le_rfl)⟩
  · -- F, F, F, T (y = 0)
    have hy0 : y = 0 := by linarith
    simpa [hy0] using DInterval.mem_zero
  · -- F, F, T, F
    exact ⟨(neg_scaleCeil_of_mul_le (p := ahi) (q := blo) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := ahi) (q := bhi) le_rfl)⟩
  · -- F, F, T, T
    exact ⟨(neg_scaleCeil_of_mul_le (p := ahi) (q := blo) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_neg_scaleFloor_mul alo bhi)⟩
  · -- F, T, F, F (x = 0)
    have hx0 : x = 0 := by linarith
    simpa [hx0] using DInterval.mem_zero
  · -- F, T, F, T (x = 0)
    have hx0 : x = 0 := by linarith
    simpa [hx0] using DInterval.mem_zero
  · -- F, T, T, F (x = 0)
    have hx0 : x = 0 := by linarith
    simpa [hx0] using DInterval.mem_zero
  · -- F, T, T, T (x = 0)
    have hx0 : x = 0 := by linarith
    simpa [hx0] using DInterval.mem_zero
  · -- T, F, F, F
    exact ⟨(neg_scaleCeil_of_mul_le (p := alo) (q := bhi) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := ahi) (q := bhi) le_rfl)⟩
  · -- T, F, F, T (y = 0)
    have hy0 : y = 0 := by linarith
    simpa [hy0] using DInterval.mem_zero
  · -- T, F, T, F
    rcases le_total 0 x with hx0 | hx0
    · exact ⟨(neg_scaleCeil_of_mul_le (p := ahi) (q := blo)
          (by simp)).trans (by nlinarith),
        (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := ahi) (q := bhi)
          (by simp))⟩
    · exact ⟨(neg_scaleCeil_of_mul_le (p := alo) (q := bhi)
          (by simp)).trans (by nlinarith),
        (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := alo) (q := blo)
          (by simp))⟩
  · -- T, F, T, T
    exact ⟨(neg_scaleCeil_of_mul_le (p := ahi) (q := blo) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := alo) (q := blo) le_rfl)⟩
  · -- T, T, F, F
    exact ⟨(neg_scaleCeil_of_mul_le (p := alo) (q := bhi) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_neg_scaleFloor_mul ahi blo)⟩
  · -- T, T, F, T (y = 0)
    have hy0 : y = 0 := by linarith
    simpa [hy0] using DInterval.mem_zero
  · -- T, T, T, F
    exact ⟨(neg_scaleCeil_of_mul_le (p := alo) (q := bhi) le_rfl).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := alo) (q := blo) le_rfl)⟩
  · -- T, T, T, T
    exact ⟨(scaleFloor_mul_le ahi bhi).trans (by nlinarith),
      (by nlinarith : x * y ≤ _).trans (le_scaleCeil_of_mul_le (p := alo) (q := blo) le_rfl)⟩

theorem DInterval.mulHi_eq_mul_hi (a b : DInterval) :
    DInterval.mulHi a b = (DInterval.mul a b).hi := by
  unfold DInterval.mulHi DInterval.mul DInterval.zero
  cases a.lo.neg <;> cases a.hi.neg <;> cases b.lo.neg <;> cases b.hi.neg <;> rfl

theorem DInterval.le_mulHi {a b : DInterval} {x y : ℝ}
    (ha : a.mem x) (hb : b.mem y) :
    x * y ≤ (DInterval.mulHi a b).toReal := by
  rw [DInterval.mulHi_eq_mul_hi]
  exact (DInterval.mem_mul ha hb).2

theorem DInterval.mem_sq {a : DInterval} {x : ℝ}
    (ha : a.mem x) : (DInterval.sq a).mem (x ^ 2) := by
  rcases a with ⟨⟨anL, alo⟩, ⟨anH, ahi⟩⟩
  unfold DInterval.mem at ha
  have hAlo : 0 ≤ (alo : ℝ) / (prawitzGridScale : ℝ) := by positivity
  have hAhi : 0 ≤ (ahi : ℝ) / (prawitzGridScale : ℝ) := by positivity
  cases anL <;> cases anH <;>
    simp only [toReal_sint_false, toReal_sint_true] at ha <;>
    unfold DInterval.sq
  · -- F, F
    exact ⟨(scaleFloor_mul_le alo alo).trans (by nlinarith),
      (by nlinarith : x ^ 2 ≤ _).trans (le_scaleCeil_of_mul_le (p := ahi) (q := ahi) le_rfl)⟩
  · -- F, T (x = 0)
    have hx0 : x = 0 := by linarith
    simpa [hx0] using DInterval.mem_zero
  · -- T, F
    set m := Nat.max alo ahi
    have hm1 : (alo : ℝ) / (prawitzGridScale : ℝ) ≤ (m : ℝ) / (prawitzGridScale : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ prawitzGridScale_pos.le
      exact_mod_cast Nat.le_max_left alo ahi
    have hm2 : (ahi : ℝ) / (prawitzGridScale : ℝ) ≤ (m : ℝ) / (prawitzGridScale : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ prawitzGridScale_pos.le
      exact_mod_cast Nat.le_max_right alo ahi
    refine ⟨by simpa [SInt.toReal_zero] using sq_nonneg x, ?_⟩
    exact (by nlinarith : x ^ 2 ≤ ((m : ℝ) / (prawitzGridScale : ℝ)) * ((m : ℝ) / (prawitzGridScale : ℝ))).trans
      (le_scaleCeil_of_mul_le (p := m) (q := m) le_rfl)
  · -- T, T
    exact ⟨(scaleFloor_mul_le ahi ahi).trans (by nlinarith),
      (by nlinarith : x ^ 2 ≤ _).trans (le_scaleCeil_of_mul_le (p := alo) (q := alo) le_rfl)⟩

private theorem powAux_mem {fuel n : Nat} (hfn : n ≤ fuel) {a : DInterval} {x : ℝ}
    (ha : a.mem x) : (DInterval.powAux fuel a n).mem (x ^ n) := by
  induction fuel generalizing a x n with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hfn
    subst hn0
    simpa [DInterval.powAux] using DInterval.mem_ofNat 1
  | succ fuel' ih =>
    unfold DInterval.powAux
    by_cases hn0 : n = 0
    · subst hn0
      simpa using DInterval.mem_ofNat 1
    · rw [nat_beq_false hn0]
      by_cases hn1 : n = 1
      · subst hn1
        simpa using ha
      · rw [nat_beq_false hn1]
        simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def, nat_mod_def]
        have hhalf_le : n / 2 ≤ fuel' := by omega
        have hhalf := ih hhalf_le (DInterval.mem_sq ha)
        by_cases hmod : n % 2 = 0
        · simp only [nat_beq_true hmod, ↓reduceIte]
          have hpow : (x ^ 2) ^ (n / 2) = x ^ n := by
            rw [← pow_mul]
            congr 1; omega
          rwa [hpow] at hhalf
        · simp only [nat_beq_false hmod, Bool.false_eq_true, ↓reduceIte]
          have hm := DInterval.mem_mul hhalf ha
          have hpow : (x ^ 2) ^ (n / 2) * x = x ^ n := by
            rw [← pow_mul, ← pow_succ]
            congr 1; omega
          rwa [hpow] at hm

theorem DInterval.mem_pow {a : DInterval} {x : ℝ} (ha : a.mem x) (n : Nat) :
    (DInterval.pow a n).mem (x ^ n) :=
  powAux_mem le_rfl ha

theorem DInterval.mem_invPos {a : DInterval} {x : ℝ}
    (hg : a.posGuard = true) (ha : a.mem x) :
    (DInterval.invPos a).mem (1 / x) := by
  have hlo_pos : 0 < a.lo.toReal := (DInterval.posGuard_iff a).mp hg
  have hx_pos : 0 < x := hlo_pos.trans_le ha.1
  have hhi_pos : 0 < a.hi.toReal := hx_pos.trans_le ha.2
  have hlo_int : 0 < a.lo.toInt := (SInt.blt_iff_toInt_lt SInt.zero a.lo).mp hg
  have hlo_neg : a.lo.neg = false := by
    cases h : a.lo.neg
    · rfl
    · exfalso; unfold SInt.toInt at hlo_int; simp only [h, ↓reduceIte] at hlo_int; omega
  have hlo_mag_pos : 1 ≤ a.lo.mag := by
    unfold SInt.toInt at hlo_int
    simp only [hlo_neg, Bool.false_eq_true, ↓reduceIte] at hlo_int
    exact_mod_cast hlo_int
  have hhi_int : 0 < a.hi.toInt := by
    unfold SInt.toReal at hhi_pos
    have : (0 : ℝ) < (a.hi.toInt : ℝ) :=
      (div_pos_iff_of_pos_right prawitzGridScale_pos).mp hhi_pos
    exact_mod_cast this
  have hhi_neg : a.hi.neg = false := by
    cases h : a.hi.neg
    · rfl
    · exfalso; unfold SInt.toInt at hhi_int; simp only [h, ↓reduceIte] at hhi_int; omega
  have hhi_mag_pos : 1 ≤ a.hi.mag := by
    unfold SInt.toInt at hhi_int
    simp only [hhi_neg, Bool.false_eq_true, ↓reduceIte] at hhi_int
    exact_mod_cast hhi_int
  have hlo_eq : a.lo.toReal = (a.lo.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal SInt.toInt; simp [hlo_neg]
  have hhi_eq : a.hi.toReal = (a.hi.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal SInt.toInt; simp [hhi_neg]
  have hG_pos : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  unfold DInterval.invPos DInterval.mem SInt.toReal SInt.toInt prawitzGridScaleSq
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_div_def, nat_add_def,
    nat_sub_def, Int.cast_natCast]
  set gg := prawitzGridScale * prawitzGridScale
  refine ⟨?_, ?_⟩
  · calc
      ((gg / a.hi.mag : Nat) : ℝ) / (prawitzGridScale : ℝ) ≤
          1 / a.hi.toReal := by
        rw [hhi_eq, one_div_div, div_le_div_iff₀ hG_pos (by exact_mod_cast hhi_mag_pos)]
        have hnat : gg / a.hi.mag * a.hi.mag ≤ gg := Nat.div_mul_le_self gg a.hi.mag
        have hreal : ((gg / a.hi.mag : Nat) : ℝ) * (a.hi.mag : ℝ) ≤
            (prawitzGridScale : ℝ) * (prawitzGridScale : ℝ) := by exact_mod_cast hnat
        linarith
      _ ≤ 1 / x := one_div_le_one_div_of_le hx_pos ha.2
  · calc
      1 / x ≤ 1 / a.lo.toReal := one_div_le_one_div_of_le hlo_pos ha.1
      _ ≤ (((gg + (a.lo.mag - 1)) / a.lo.mag : Nat) : ℝ) / (prawitzGridScale : ℝ) := by
        rw [hlo_eq, one_div_div, div_le_div_iff₀ (by exact_mod_cast hlo_mag_pos) hG_pos]
        set q := (gg + (a.lo.mag - 1)) / a.lo.mag
        have hnat : gg ≤ a.lo.mag * q := le_mul_cdiv_nat gg a.lo.mag hlo_mag_pos
        have hreal : (prawitzGridScale : ℝ) * (prawitzGridScale : ℝ) ≤
            (a.lo.mag : ℝ) * (q : ℝ) := by exact_mod_cast hnat
        linarith

theorem DInterval.mem_divPos {a b : DInterval} {x y : ℝ}
    (hg : b.posGuard = true) (ha : a.mem x) (hb : b.mem y) :
    (DInterval.divPos a b).mem (x / y) := by
  rw [div_eq_mul_one_div]
  exact DInterval.mem_mul ha (DInterval.mem_invPos hg hb)

private theorem toInt_eq_mag_of_ble_zero {s : SInt} (hs : SInt.ble SInt.zero s = true) :
    s.toInt = (s.mag : ℤ) := by
  have h := (SInt.ble_iff_toInt_le SInt.zero s).mp hs
  rw [SInt.toInt_zero] at h
  cases s with
  | mk neg mag =>
    unfold SInt.toInt at h ⊢
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega

theorem DInterval.mem_sqrtChecked {a y : DInterval} {x : ℝ}
    (hsqrt : DInterval.sqrtChecked a = some y) (ha : a.mem x) :
    y.mem (Real.sqrt x) := by
  dsimp only [DInterval.sqrtChecked] at hsqrt
  obtain ⟨hg, hsqrt⟩ := option_ite_bind_some hsqrt
  set nlo := Nat.mul prawitzGridScale a.lo.mag
  set nhi := Nat.mul prawitzGridScale a.hi.mag
  set slo := isqrtNat nlo
  set slo1 := Nat.add slo 1
  set shi :=
    if Nat.beq nlo nhi then
      if Nat.beq (Nat.mul slo slo) nlo then slo else slo1
    else if Nat.ble nhi (Nat.mul slo1 slo1) then
      slo1
    else
      let rhi :=
        if !Nat.beq slo 0 && Nat.ble a.hi.mag (Nat.mul 4 a.lo.mag) then
          let s0 := Nat.div (Nat.add slo (Nat.div nhi slo)) 2
          let s2 := isqrtNewtonAux 6 nhi (Nat.add s0 1)
          if Nat.ble (Nat.mul s2 s2) nhi then s2 else Nat.sub s2 1
        else
          isqrtNat nhi
      if Nat.beq (Nat.mul rhi rhi) nhi then rhi else Nat.add rhi 1
  obtain ⟨hbr, rfl⟩ := option_ite_some hsqrt
  rw [Bool.and_eq_true] at hg hbr
  have hlo_z := toInt_eq_mag_of_ble_zero hg.1
  have hhi_z := toInt_eq_mag_of_ble_zero hg.2
  have hlo_eq : a.lo.toReal = (a.lo.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal; rw [hlo_z]; simp
  have hhi_eq : a.hi.toReal = (a.hi.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal; rw [hhi_z]; simp
  have hG_pos : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  have hslo_nat : slo * slo ≤ prawitzGridScale * a.lo.mag := Nat.le_of_ble_eq_true hbr.1
  have hshi_nat : prawitzGridScale * a.hi.mag ≤ shi * shi := Nat.le_of_ble_eq_true hbr.2
  unfold DInterval.mem SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    calc
      ((slo : ℝ) / (prawitzGridScale : ℝ)) ^ 2 =
          ((slo : ℝ) * (slo : ℝ)) / ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) := by ring
      _ ≤ ((prawitzGridScale : ℝ) * (a.lo.mag : ℝ)) /
          ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hslo_nat
      _ = a.lo.toReal := by
        rw [hlo_eq]; field_simp [hG_pos.ne']
      _ ≤ x := ha.1
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      x ≤ a.hi.toReal := ha.2
      _ = ((prawitzGridScale : ℝ) * (a.hi.mag : ℝ)) /
          ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) := by
        rw [hhi_eq]; field_simp [hG_pos.ne']
      _ ≤ ((shi : ℝ) * (shi : ℝ)) / ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hshi_nat
      _ = ((shi : ℝ) / (prawitzGridScale : ℝ)) ^ 2 := by ring

theorem DInterval.mem_sqrtCheckedPos {a y : DInterval} {x : ℝ}
    (hsqrt : DInterval.sqrtCheckedPos a = some y) (ha : a.mem x) :
    y.mem (Real.sqrt x) ∧ y.posGuard = true ∧ 0 < x := by
  dsimp only [DInterval.sqrtCheckedPos] at hsqrt
  obtain ⟨hapos, hsqrt⟩ := option_ite_bind_some hsqrt
  cases hs : DInterval.sqrtChecked a with
  | none => rw [hs] at hsqrt; cases hsqrt
  | some y0 =>
    rw [hs] at hsqrt
    dsimp only at hsqrt
    obtain ⟨hypos, rfl⟩ := option_ite_some hsqrt
    exact ⟨DInterval.mem_sqrtChecked hs ha, hypos, DInterval.pos_of_posGuard hapos ha⟩

/-! ### 2.3 Transcendental and Profile Constant Soundness -/

theorem DInterval.mem_pi : DInterval.pi.mem Real.pi := by
  have hpi_eq : DInterval.pi =
      DInterval.hullURat ⟨314159265358979323846, 100000000000000000000⟩
        ⟨314159265358979323847, 100000000000000000000⟩ := rfl
  rw [hpi_eq]
  refine DInterval.mem_hullURat (by decide) (by decide) ⟨?_, ?_⟩
  · have h : (⟨314159265358979323846, 100000000000000000000⟩ : URat).toReal =
        (3.14159265358979323846 : ℝ) := by
      unfold URat.toReal; norm_num
    rw [h]
    exact Real.pi_gt_d20.le
  · have h : (⟨314159265358979323847, 100000000000000000000⟩ : URat).toReal =
        (3.14159265358979323847 : ℝ) := by
      unfold URat.toReal; norm_num
    rw [h]
    exact Real.pi_lt_d20.le

theorem DInterval.pi_posGuard : DInterval.pi.posGuard = true := by
  decide

theorem DInterval.mem_invPiVal : DInterval.invPiVal.mem (1 / Real.pi) := by
  have heq : DInterval.invPiVal = DInterval.invPos DInterval.pi := rfl
  rw [heq]
  exact DInterval.mem_invPos DInterval.pi_posGuard DInterval.mem_pi

theorem DInterval.twoPiLoVal_le_two_pi : DInterval.twoPiLoVal.toReal ≤ 2 * Real.pi := by
  have heq : DInterval.twoPiLoVal = (DInterval.mul (DInterval.ofNat 2) DInterval.pi).lo := rfl
  rw [heq]
  exact (DInterval.mem_mul (by simpa using DInterval.mem_ofNat 2) DInterval.mem_pi).1

theorem DInterval.mem_clampUnit {a : DInterval} {x : ℝ}
    (ha : a.mem x) (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) :
    (DInterval.clampUnit a).mem x := by
  unfold DInterval.clampUnit DInterval.mem
  rw [SInt.toReal_max, SInt.toReal_min, SInt.toReal_negate, DInterval.toReal_ofNat_hi]
  simp only [Nat.cast_one]
  exact ⟨max_le ha.1 hx_lo, le_min ha.2 hx_hi⟩

/-- Imaginary part of `expImagTaylorRem (2 * m) u` equals `sin u` minus its degree-`(2m - 1)` sum. -/
theorem im_expImagTaylorRem_two_mul (m : ℕ) (u : ℝ) :
    (expImagTaylorRem (2 * m) u).im =
      Real.sin u - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  unfold expImagTaylorRem
  have hexp_im : (Complex.exp (Complex.I * (u : ℂ))).im = Real.sin u := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  rw [Complex.sub_im, hexp_im, Complex.im_sum]
  congr 1
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have heven :
        ((Complex.I * (u : ℂ)) ^ (2 * k) / (((2 * k).factorial : ℕ) : ℂ)).im = 0 := by
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      let r : ℝ := (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)
      have hcast :
          ((-1 : ℂ) ^ k * (u : ℂ) ^ (2 * k) / (((2 * k).factorial : ℕ) : ℂ)) = (r : ℂ) := by
        dsimp [r]; push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hodd :
        ((Complex.I * (u : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℂ)).im =
          (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      rw [pow_succ, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      let r : ℝ := (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
      have hr : (r : ℂ) = (-1 : ℂ) ^ k * (u : ℂ) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℂ) := by
        dsimp [r]; push_cast; rfl
      have hcast :
          ((-1 : ℂ) ^ k * (u : ℂ) ^ (2 * k) * (Complex.I * (u : ℂ)) /
              (((2 * k + 1).factorial : ℕ) : ℂ)) =
            Complex.I * (r : ℂ) := by
        rw [hr]; ring
      rw [hcast, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [r]
      ring
    rw [heven, hodd]
    ring

private theorem prodRangeAux_eq {fuel lo len : Nat} (hfn : len ≤ fuel) :
    prodRangeAux fuel lo len = ∏ j ∈ Finset.Ico lo (lo + len), (j + 1) := by
  induction fuel generalizing lo len with
  | zero =>
    have h0 : len = 0 := Nat.eq_zero_of_le_zero hfn
    subst h0
    simp [prodRangeAux]
  | succ fuel' ih =>
    unfold prodRangeAux
    by_cases h0 : len = 0
    · subst h0; simp
    · simp only [nat_beq_false h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1; simp
      · simp only [nat_beq_false h1, Bool.false_eq_true, ↓reduceIte,
          nat_div_def, nat_add_def, nat_sub_def, nat_mul_def]
        rw [ih (by omega), ih (by omega)]
        have hsplit : lo + len / 2 + (len - len / 2) = lo + len := by omega
        rw [hsplit, Finset.prod_Ico_consecutive _ (by omega) (by omega)]

private theorem factNat_eq (k : Nat) : factNat k = k.factorial := by
  unfold factNat
  rw [prodRangeAux_eq le_rfl, Nat.zero_add, ← Finset.range_eq_Ico]
  exact Finset.prod_range_add_one_eq_factorial k

private theorem sinCosLoopAux_mem {mI m2 : DInterval} {r : ℝ}
    (hmI : mI.mem r) (hm2 : m2.mem (r ^ 2))
    (rem k : Nat) {mPow : DInterval} {factEven : Nat} {accSin accCos : DInterval}
    {sAcc cAcc : ℝ}
    (hmPow : mPow.mem (r ^ (2 * k)))
    (hfact : factEven = (2 * k).factorial)
    (hsAcc : accSin.mem sAcc) (hcAcc : accCos.mem cAcc) :
    (DInterval.sinCosLoopAux mI m2 rem k mPow factEven accSin accCos).1.mem
        (sAcc + ∑ j ∈ Finset.Ico k (k + rem),
          (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) ∧
      (DInterval.sinCosLoopAux mI m2 rem k mPow factEven accSin accCos).2.mem
        (cAcc + ∑ j ∈ Finset.Ico k (k + rem),
          (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  induction rem generalizing k mPow factEven accSin accCos sAcc cAcc with
  | zero =>
    simpa [DInterval.sinCosLoopAux] using ⟨hsAcc, hcAcc⟩
  | succ rem' ih =>
    unfold DInterval.sinCosLoopAux
    simp only [nat_mod_def, nat_add_def, nat_mul_def]
    have hpCos : (DInterval.divNat mPow factEven).mem
        (r ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      rw [hfact]
      exact DInterval.mem_divNat hmPow (Nat.factorial_pos (2 * k))
    have htermCos :
        (if Nat.beq (k % 2) 0 then DInterval.divNat mPow factEven
         else DInterval.neg (DInterval.divNat mPow factEven)).mem
          ((-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      by_cases hmod : k % 2 = 0
      · simp only [nat_beq_true hmod, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hmod)
        simpa [hpow] using hpCos
      · simp only [nat_beq_false hmod, Bool.false_eq_true, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        have hneg := DInterval.mem_neg hpCos
        have heq : -(r ^ (2 * k) / ((2 * k).factorial : ℝ)) =
            (-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ) := by rw [hpow]; ring
        rwa [heq] at hneg
    have haccCos' := DInterval.mem_add hcAcc htermCos
    have hmPowOdd : (DInterval.mul mPow mI).mem (r ^ (2 * k + 1)) := by
      rw [pow_succ]; exact DInterval.mem_mul hmPow hmI
    have hfactOdd : factEven * (2 * k + 1) = (2 * k + 1).factorial := by
      rw [hfact, mul_comm, ← Nat.factorial_succ]
    have hpSin : (DInterval.divNat (DInterval.mul mPow mI) (factEven * (2 * k + 1))).mem
        (r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      rw [hfactOdd]
      exact DInterval.mem_divNat hmPowOdd (Nat.factorial_pos (2 * k + 1))
    have htermSin :
        (if Nat.beq (k % 2) 0 then
           DInterval.divNat (DInterval.mul mPow mI) (factEven * (2 * k + 1))
         else
           DInterval.neg (DInterval.divNat (DInterval.mul mPow mI) (factEven * (2 * k + 1)))).mem
          ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      by_cases hmod : k % 2 = 0
      · simp only [nat_beq_true hmod, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hmod)
        simpa [hpow] using hpSin
      · simp only [nat_beq_false hmod, Bool.false_eq_true, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        have hneg := DInterval.mem_neg hpSin
        have heq : -(r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
            (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by rw [hpow]; ring
        rwa [heq] at hneg
    have haccSin' := DInterval.mem_add hsAcc htermSin
    by_cases hrem0 : rem' = 0
    · subst hrem0
      simp only [nat_beq_true rfl, ↓reduceIte, Nat.zero_add]
      rw [Finset.sum_Ico_succ_top (le_refl k), Finset.sum_Ico_succ_top (le_refl k)]
      simpa only [Finset.Ico_self, Finset.sum_empty, zero_add] using ⟨haccSin', haccCos'⟩
    · simp only [nat_beq_false hrem0, Bool.false_eq_true, ↓reduceIte]
      have hmPow' : (DInterval.mul mPow m2).mem (r ^ (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        exact DInterval.mem_mul hmPow hm2
      have hfactEven' : factEven * (2 * k + 1) * (2 * k + 1 + 1) = (2 * (k + 1)).factorial := by
        rw [hfactOdd, mul_comm, ← Nat.factorial_succ]
        congr 1
      have hrec := ih (k := k + 1) hmPow' hfactEven' haccSin' haccCos'
      have hbound : k + 1 + rem' = k + (rem' + 1) := by omega
      rw [hbound] at hrec
      have hsumS := Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := k + (rem' + 1)) (by omega)
        (fun j => (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      have hsumC := Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := k + (rem' + 1)) (by omega)
        (fun j => (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ))
      rw [hsumS, hsumC]
      have heqS : sAcc + ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) =
          sAcc + (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by ring
      have heqC : cAcc + ((-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)) =
          cAcc + (-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ) := by ring
      rw [heqS, heqC]
      exact hrec

private theorem abs_sin_sub_sin_le_abs (u r : ℝ) :
    |Real.sin u - Real.sin r| ≤ |u - r| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (Set.mem_univ r) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem abs_cos_sub_cos_le_abs (u r : ℝ) :
    |Real.cos u - Real.cos r| ≤ |u - r| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun x => -Real.sin x) (s := Set.univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
    convex_univ (Set.mem_univ r) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem half_pow_16_div_fact_le_ulp :
    (1 / 2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem one_pow_20_div_fact_le_ulp :
    (1 : ℝ) ^ 20 / ((20 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem two_pow_26_div_fact_le_ulp :
    (2 : ℝ) ^ 26 / ((26 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem three_pow_30_div_fact_le_ulp :
    (3 : ℝ) ^ 30 / ((30 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem four_pow_36_div_fact_le_ulp :
    (4 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem seven_pow_46_div_fact_le_ulp :
    (7 : ℝ) ^ 46 / ((46 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

theorem DInterval.mem_sinCosChecked {x sI cI : DInterval} {u : ℝ}
    (h : DInterval.sinCosChecked x = some (sI, cI)) (hx : x.mem u) :
    sI.mem (Real.sin u) ∧ cI.mem (Real.cos u) := by
  unfold DInterval.sinCosChecked at h
  obtain ⟨hg, hpair⟩ := option_ite_some h
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  rw [Bool.and_eq_true] at hg
  have hhi7 : x.hi.toReal ≤ 7 := by
    have hble := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 7).hi).mp hg.2
    rwa [DInterval.toReal_ofNat_hi, Nat.cast_ofNat] at hble
  set steps : Nat :=
    if SInt.ble x.hi ⟨false, 576460752303423488⟩ then 8
    else if SInt.ble x.hi (DInterval.ofNat 1).hi then 10
    else if SInt.ble x.hi (DInterval.ofNat 2).hi then 13
    else if SInt.ble x.hi (DInterval.ofNat 3).hi then 15
    else if SInt.ble x.hi (DInterval.ofNat 4).hi then 18
    else 23
  set m := SInt.maxZero (SInt.fdivNat (SInt.add x.lo x.hi) 2)
  set rad := SInt.max (SInt.sub m x.lo) (SInt.sub x.hi m)
  set mI : DInterval := ⟨m, m⟩
  set m2 := DInterval.mul mI mI
  set scPair := DInterval.sinCosLoopAux mI m2 steps 0 (DInterval.ofNat 1) 1 DInterval.zero DInterval.zero
  set ss := scPair.1
  set sc := scPair.2
  set pad := SInt.add rad ⟨false, 1⟩
  set padI : DInterval := ⟨SInt.negate pad, pad⟩
  have hm_nn : 0 ≤ m.toReal := by
    rw [SInt.toReal_maxZero]
    exact le_max_left 0 _
  have hm_le_of_hi : ∀ B : ℝ, 0 ≤ B → x.hi.toReal ≤ B → m.toReal ≤ B := by
    intro B hB0 hhiB
    rw [SInt.toReal_maxZero]
    refine max_le hB0 ?_
    calc
      (SInt.fdivNat (SInt.add x.lo x.hi) 2).toReal ≤ (SInt.add x.lo x.hi).toReal / 2 :=
        SInt.toReal_fdivNat_le _ (by decide)
      _ = (x.lo.toReal + x.hi.toReal) / 2 := by rw [SInt.toReal_add]
      _ ≤ B := by linarith [hx.1, hx.2]
  have hdist : |u - m.toReal| ≤ rad.toReal := by
    have hrad_eq : rad.toReal = Max.max (m.toReal - x.lo.toReal) (x.hi.toReal - m.toReal) := by
      simp [rad]
    rw [hrad_eq]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : m.toReal - x.lo.toReal ≤ Max.max (m.toReal - x.lo.toReal) (x.hi.toReal - m.toReal) :=
        le_max_left _ _
      linarith [hx.1]
    · have : x.hi.toReal - m.toReal ≤ Max.max (m.toReal - x.lo.toReal) (x.hi.toReal - m.toReal) :=
        le_max_right _ _
      linarith [hx.2]
  have hmI : mI.mem m.toReal := ⟨le_rfl, le_rfl⟩
  have hm2 : m2.mem (m.toReal ^ 2) := by
    rw [_root_.sq]; exact DInterval.mem_mul hmI hmI
  have hloop := sinCosLoopAux_mem hmI hm2 steps 0 (factEven := 1)
    (by simpa using DInterval.mem_ofNat 1) rfl DInterval.mem_zero DInterval.mem_zero
  have hss : ss.mem
      (∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
    simpa only [zero_add, Nat.zero_add, ← Finset.range_eq_Ico] using hloop.1
  have hsc : sc.mem
      (∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    simpa only [zero_add, Nat.zero_add, ← Finset.range_eq_Ico] using hloop.2
  have hrem_norm : ‖expImagTaylorRem (2 * steps) m.toReal‖ ≤ (SInt.mk false 1).toReal := by
    dsimp only [steps]
    by_cases hbh : SInt.ble x.hi ⟨false, 576460752303423488⟩ = true
    · rw [hbh]; simp only [↓reduceIte, show 2 * 8 = 16 by rfl]
      have hhih : x.hi.toReal ≤ 1 / 2 := by
        have hb := (SInt.ble_iff_toReal_le x.hi ⟨false, 576460752303423488⟩).mp hbh
        have hval : (⟨false, 576460752303423488⟩ : SInt).toReal = (1 / 2 : ℝ) := by
          unfold SInt.toReal SInt.toInt; rw [prawitzGridScale_eq]; norm_num
        rwa [hval] at hb
      have hm_le := hm_le_of_hi (1 / 2) (by positivity) hhih
      calc
        ‖expImagTaylorRem 16 m.toReal‖ ≤ |m.toReal| ^ 16 / ((16 : ℕ).factorial : ℝ) :=
          norm_expImagTaylorRem_le 16 m.toReal
        _ ≤ (1 / 2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ) := by
          rw [abs_of_nonneg hm_nn]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 16) (by positivity)
        _ ≤ (SInt.mk false 1).toReal := half_pow_16_div_fact_le_ulp
    · rw [Bool.eq_false_iff.mpr hbh]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : SInt.ble x.hi (DInterval.ofNat 1).hi = true
      · rw [hb1]; simp only [↓reduceIte, show 2 * 10 = 20 by rfl]
        have hhi1 : x.hi.toReal ≤ 1 := by
          have hb := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 1).hi).mp hb1
          rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hb
        have hm_le := hm_le_of_hi 1 (by positivity) hhi1
        calc
          ‖expImagTaylorRem 20 m.toReal‖ ≤ |m.toReal| ^ 20 / ((20 : ℕ).factorial : ℝ) :=
            norm_expImagTaylorRem_le 20 m.toReal
          _ ≤ (1 : ℝ) ^ 20 / ((20 : ℕ).factorial : ℝ) := by
            rw [abs_of_nonneg hm_nn]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 20) (by positivity)
          _ ≤ (SInt.mk false 1).toReal := one_pow_20_div_fact_le_ulp
      · rw [Bool.eq_false_iff.mpr hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hb2 : SInt.ble x.hi (DInterval.ofNat 2).hi = true
        · rw [hb2]; simp only [↓reduceIte, show 2 * 13 = 26 by rfl]
          have hhi2 : x.hi.toReal ≤ 2 := by
            have hb := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 2).hi).mp hb2
            rwa [DInterval.toReal_ofNat_hi, Nat.cast_ofNat] at hb
          have hm_le := hm_le_of_hi 2 (by positivity) hhi2
          calc
            ‖expImagTaylorRem 26 m.toReal‖ ≤ |m.toReal| ^ 26 / ((26 : ℕ).factorial : ℝ) :=
              norm_expImagTaylorRem_le 26 m.toReal
            _ ≤ (2 : ℝ) ^ 26 / ((26 : ℕ).factorial : ℝ) := by
              rw [abs_of_nonneg hm_nn]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 26) (by positivity)
            _ ≤ (SInt.mk false 1).toReal := two_pow_26_div_fact_le_ulp
        · rw [Bool.eq_false_iff.mpr hb2]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hb3 : SInt.ble x.hi (DInterval.ofNat 3).hi = true
          · rw [hb3]; simp only [↓reduceIte, show 2 * 15 = 30 by rfl]
            have hhi3 : x.hi.toReal ≤ 3 := by
              have hb := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 3).hi).mp hb3
              rwa [DInterval.toReal_ofNat_hi, Nat.cast_ofNat] at hb
            have hm_le := hm_le_of_hi 3 (by positivity) hhi3
            calc
              ‖expImagTaylorRem 30 m.toReal‖ ≤ |m.toReal| ^ 30 / ((30 : ℕ).factorial : ℝ) :=
                norm_expImagTaylorRem_le 30 m.toReal
              _ ≤ (3 : ℝ) ^ 30 / ((30 : ℕ).factorial : ℝ) := by
                rw [abs_of_nonneg hm_nn]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 30) (by positivity)
              _ ≤ (SInt.mk false 1).toReal := three_pow_30_div_fact_le_ulp
          · rw [Bool.eq_false_iff.mpr hb3]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hb4 : SInt.ble x.hi (DInterval.ofNat 4).hi = true
            · rw [hb4]; simp only [↓reduceIte, show 2 * 18 = 36 by rfl]
              have hhi4 : x.hi.toReal ≤ 4 := by
                have hb := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 4).hi).mp hb4
                rwa [DInterval.toReal_ofNat_hi, Nat.cast_ofNat] at hb
              have hm_le := hm_le_of_hi 4 (by positivity) hhi4
              calc
                ‖expImagTaylorRem 36 m.toReal‖ ≤ |m.toReal| ^ 36 / ((36 : ℕ).factorial : ℝ) :=
                  norm_expImagTaylorRem_le 36 m.toReal
                _ ≤ (4 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) := by
                  rw [abs_of_nonneg hm_nn]
                  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 36) (by positivity)
                _ ≤ (SInt.mk false 1).toReal := four_pow_36_div_fact_le_ulp
            · rw [Bool.eq_false_iff.mpr hb4]; simp only [Bool.false_eq_true, ↓reduceIte, show 2 * 23 = 46 by rfl]
              have hm_le := hm_le_of_hi 7 (by positivity) hhi7
              calc
                ‖expImagTaylorRem 46 m.toReal‖ ≤ |m.toReal| ^ 46 / ((46 : ℕ).factorial : ℝ) :=
                  norm_expImagTaylorRem_le 46 m.toReal
                _ ≤ (7 : ℝ) ^ 46 / ((46 : ℕ).factorial : ℝ) := by
                  rw [abs_of_nonneg hm_nn]
                  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le 46) (by positivity)
                _ ≤ (SInt.mk false 1).toReal := seven_pow_46_div_fact_le_ulp
  have hcos_err :
      |Real.cos u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
        pad.toReal := by
    have hre := re_expImagTaylorRem_two_mul steps m.toReal
    have hrem_c :
        |Real.cos m.toReal -
            ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
          (SInt.mk false 1).toReal := by
      rw [← hre]
      exact (Complex.abs_re_le_norm _).trans hrem_norm
    have hpad_eq : pad.toReal = rad.toReal + (SInt.mk false 1).toReal := by simp [pad]
    rw [hpad_eq]
    calc
      |Real.cos u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
          |Real.cos u - Real.cos m.toReal| +
            |Real.cos m.toReal -
              ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)| :=
        abs_sub_le _ _ _
      _ ≤ rad.toReal + (SInt.mk false 1).toReal :=
        add_le_add ((abs_cos_sub_cos_le_abs u m.toReal).trans hdist) hrem_c
  have hsin_err :
      |Real.sin u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
        pad.toReal := by
    have him := im_expImagTaylorRem_two_mul steps m.toReal
    have hrem_s :
        |Real.sin m.toReal -
            ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
          (SInt.mk false 1).toReal := by
      rw [← him]
      exact (Complex.abs_im_le_norm _).trans hrem_norm
    have hpad_eq : pad.toReal = rad.toReal + (SInt.mk false 1).toReal := by simp [pad]
    rw [hpad_eq]
    calc
      |Real.sin u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| ≤
          |Real.sin u - Real.sin m.toReal| +
            |Real.sin m.toReal -
              ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)| :=
        abs_sub_le _ _ _
      _ ≤ rad.toReal + (SInt.mk false 1).toReal :=
        add_le_add ((abs_sin_sub_sin_le_abs u m.toReal).trans hdist) hrem_s
  have hpad_sin : padI.mem
      (Real.sin u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
    dsimp [padI, DInterval.mem]
    rw [SInt.toReal_negate]
    exact abs_le.mp hsin_err
  have hpad_cos : padI.mem
      (Real.cos u - ∑ j ∈ Finset.range steps, (-1 : ℝ) ^ j * m.toReal ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    dsimp [padI, DInterval.mem]
    rw [SInt.toReal_negate]
    exact abs_le.mp hcos_err
  refine ⟨DInterval.mem_clampUnit ?_ (Real.neg_one_le_sin u) (Real.sin_le_one u),
    DInterval.mem_clampUnit ?_ (Real.neg_one_le_cos u) (Real.cos_le_one u)⟩
  · have hm_add := DInterval.mem_add hss hpad_sin
    simpa only [add_sub_cancel] using hm_add
  · have hm_add := DInterval.mem_add hsc hpad_cos
    simpa only [add_sub_cancel] using hm_add

private theorem expNegLoopAux_mem {sI : DInterval} {s : ℝ} (hsI : sI.mem s)
    (rem k : Nat) {sPow : DInterval} {fact : Nat} {acc : DInterval} {eAcc : ℝ}
    (hsPow : sPow.mem (s ^ k)) (hfact : fact = k.factorial) (heAcc : acc.mem eAcc) :
    (DInterval.expNegLoopAux sI rem k sPow fact acc).mem
      (eAcc + ∑ j ∈ Finset.Ico k (k + rem), (-s) ^ j / (j.factorial : ℝ)) := by
  induction rem generalizing k sPow fact acc eAcc with
  | zero =>
    simpa [DInterval.expNegLoopAux] using heAcc
  | succ rem' ih =>
    unfold DInterval.expNegLoopAux
    simp only [nat_mod_def, nat_add_def, nat_mul_def]
    have hp : (DInterval.divNat sPow fact).mem (s ^ k / (k.factorial : ℝ)) := by
      rw [hfact]; exact DInterval.mem_divNat hsPow (Nat.factorial_pos k)
    have hterm :
        (if Nat.beq (k % 2) 0 then DInterval.divNat sPow fact
         else DInterval.neg (DInterval.divNat sPow fact)).mem
          ((-s) ^ k / (k.factorial : ℝ)) := by
      by_cases hmod : k % 2 = 0
      · simp only [nat_beq_true hmod, ↓reduceIte]
        have hpow : (-s) ^ k = s ^ k := (Nat.even_iff.mpr hmod).neg_pow s
        rwa [← hpow] at hp
      · simp only [nat_beq_false hmod, Bool.false_eq_true, ↓reduceIte]
        have hpow : (-s) ^ k = -(s ^ k) := (Nat.odd_iff.mpr (by omega)).neg_pow s
        have hneg := DInterval.mem_neg hp
        have heq : -(s ^ k / (k.factorial : ℝ)) = (-s) ^ k / (k.factorial : ℝ) := by
          rw [hpow]; ring
        rwa [heq] at hneg
    have hacc' := DInterval.mem_add heAcc hterm
    by_cases hrem0 : rem' = 0
    · subst hrem0
      simp only [nat_beq_true rfl, ↓reduceIte, Nat.zero_add]
      rw [Finset.sum_Ico_succ_top (le_refl k)]
      simpa only [Finset.Ico_self, Finset.sum_empty, zero_add] using hacc'
    · simp only [nat_beq_false hrem0, Bool.false_eq_true, ↓reduceIte]
      have hsPow' : (DInterval.mul sPow sI).mem (s ^ (k + 1)) := by
        rw [pow_succ]; exact DInterval.mem_mul hsPow hsI
      have hfact' : fact * (k + 1) = (k + 1).factorial := by
        rw [hfact, mul_comm, ← Nat.factorial_succ]
      have hrec := ih (k := k + 1) hsPow' hfact' hacc'
      have hbound : k + 1 + rem' = k + (rem' + 1) := by omega
      rw [hbound] at hrec
      have hsum := Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := k + (rem' + 1)) (by omega)
        (fun j => (-s) ^ j / (j.factorial : ℝ))
      rw [hsum]
      have heq : eAcc + ((-s) ^ k / (k.factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)), (-s) ^ j / (j.factorial : ℝ)) =
          eAcc + (-s) ^ k / (k.factorial : ℝ) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)), (-s) ^ j / (j.factorial : ℝ) := by ring
      rwa [heq]

private theorem inv_sixtyfour_pow_8_div_fact_le_ulp :
    (1 / 64 : ℝ) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem inv_sixteen_pow_10_div_fact_le_ulp :
    (1 / 16 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem inv_four_pow_14_div_fact_le_ulp :
    (1 / 4 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem inv_fact_20_le_ulp :
    (1 : ℝ) / ((20 : ℕ).factorial : ℝ) ≤ (SInt.mk false 1).toReal := by
  unfold SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num [Nat.factorial]

private theorem maxZero_neg_false (a : SInt) : (SInt.maxZero a).neg = false := by
  cases a with
  | mk neg mag => cases neg <;> rfl

theorem DInterval.mem_expNegUnitChecked {x eI : DInterval} {u : ℝ}
    (h : DInterval.expNegUnitChecked x = some eI) (hx : x.mem u) :
    eI.mem (Real.exp (-u)) := by
  unfold DInterval.expNegUnitChecked at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  rw [Bool.and_eq_true] at hg
  have hlo0 : 0 ≤ x.lo.toReal := (DInterval.nonnegGuard_iff x).mp hg.1
  have hu0 : 0 ≤ u := hlo0.trans hx.1
  have hhi1 : x.hi.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 1).hi).mp hg.2
    rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
  have hhi0 : 0 ≤ x.hi.toReal := hu0.trans hx.2
  have hlo_le_hi : x.lo.toReal ≤ x.hi.toReal := hx.1.trans hx.2
  set hiClean := SInt.maxZero x.hi
  set loClean := SInt.maxZero x.lo
  have hhiClean_r : hiClean.toReal = x.hi.toReal := by
    rw [SInt.toReal_maxZero, max_eq_right hhi0]
  have hloClean_r : loClean.toReal = x.lo.toReal := by
    rw [SInt.toReal_maxZero, max_eq_right hlo0]
  have hhiClean_mag : hiClean.toReal = (hiClean.mag : ℝ) / (prawitzGridScale : ℝ) := by
    have hnf : hiClean.neg = false := maxZero_neg_false x.hi
    unfold SInt.toReal SInt.toInt
    simp [hnf]
  set steps : Nat :=
    if Nat.ble (Nat.mul 64 hiClean.mag) prawitzGridScale then 8
    else if Nat.ble (Nat.mul 16 hiClean.mag) prawitzGridScale then 10
    else if Nat.ble (Nat.mul 4 hiClean.mag) prawitzGridScale then 14
    else 20
  set eHi := DInterval.expNegLoopAux ⟨hiClean, hiClean⟩ steps 0 (DInterval.ofNat 1) 1 DInterval.zero
  set eLo :=
    if Nat.beq loClean.mag hiClean.mag then eHi
    else DInterval.expNegLoopAux ⟨loClean, loClean⟩ steps 0 (DInterval.ofNat 1) 1 DInterval.zero
  have heLo_eq : eLo =
      DInterval.expNegLoopAux ⟨loClean, loClean⟩ steps 0 (DInterval.ofNat 1) 1 DInterval.zero := by
    dsimp only [eLo, eHi]
    by_cases hbeq : Nat.beq loClean.mag hiClean.mag = true
    · rw [hbeq]; simp only [↓reduceIte]
      have hmag : loClean.mag = hiClean.mag := Nat.eq_of_beq_eq_true hbeq
      have hclean : hiClean = loClean := by
        cases h1 : hiClean with
        | mk hn hm =>
          cases h2 : loClean with
          | mk ln lm =>
            have hn0 : hn = false := by
              have h0 := maxZero_neg_false x.hi
              change hiClean.neg = false at h0
              rw [h1] at h0
              exact h0
            have ln0 : ln = false := by
              have h0 := maxZero_neg_false x.lo
              change loClean.neg = false at h0
              rw [h2] at h0
              exact h0
            have hm_eq : hm = lm := by simpa [h1, h2] using hmag.symm
            subst hn0 ln0 hm_eq; rfl
      rw [hclean]
    · rw [Bool.eq_false_iff.mpr hbeq]; simp
  have heHi : eHi.mem (∑ j ∈ Finset.range steps, (-x.hi.toReal) ^ j / (j.factorial : ℝ)) := by
    have hm := expNegLoopAux_mem (sI := ⟨hiClean, hiClean⟩) (s := x.hi.toReal)
      ⟨hhiClean_r.le, hhiClean_r.ge⟩ steps 0 (fact := 1)
      (by simpa using DInterval.mem_ofNat 1) rfl DInterval.mem_zero
    simpa only [zero_add, Nat.zero_add, ← Finset.range_eq_Ico] using hm
  have heLo : eLo.mem (∑ j ∈ Finset.range steps, (-x.lo.toReal) ^ j / (j.factorial : ℝ)) := by
    rw [heLo_eq]
    have hm := expNegLoopAux_mem (sI := ⟨loClean, loClean⟩) (s := x.lo.toReal)
      ⟨hloClean_r.le, hloClean_r.ge⟩ steps 0 (fact := 1)
      (by simpa using DInterval.mem_ofNat 1) rfl DInterval.mem_zero
    simpa only [zero_add, Nat.zero_add, ← Finset.range_eq_Ico] using hm
  have hrem_bound : ∀ s : ℝ, 0 ≤ s → s ≤ x.hi.toReal →
      |expNegTaylorRem steps s| ≤ (SInt.mk false 1).toReal := by
    intro s hs0 hs_hi
    have hG_pos : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
    dsimp only [steps]
    by_cases hb64 : Nat.ble (Nat.mul 64 hiClean.mag) prawitzGridScale = true
    · rw [hb64]; simp only [↓reduceIte]
      have hnat : 64 * hiClean.mag ≤ prawitzGridScale := Nat.le_of_ble_eq_true hb64
      have hreal : (64 : ℝ) * (hiClean.mag : ℝ) ≤ (prawitzGridScale : ℝ) := by exact_mod_cast hnat
      have hs64 : s ≤ 1 / 64 := by
        have hhi64 : x.hi.toReal ≤ 1 / 64 := by
          rw [← hhiClean_r, hhiClean_mag, div_le_div_iff₀ hG_pos (by positivity)]
          linarith
        exact hs_hi.trans hhi64
      calc
        |expNegTaylorRem 8 s| ≤ s ^ 8 / ((8 : ℕ).factorial : ℝ) := abs_expNegTaylorRem_le 8 hs0
        _ ≤ (1 / 64 : ℝ) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hs64 8) (by positivity)
        _ ≤ (SInt.mk false 1).toReal := inv_sixtyfour_pow_8_div_fact_le_ulp
    · rw [Bool.eq_false_iff.mpr hb64]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hb16 : Nat.ble (Nat.mul 16 hiClean.mag) prawitzGridScale = true
      · rw [hb16]; simp only [↓reduceIte]
        have hnat : 16 * hiClean.mag ≤ prawitzGridScale := Nat.le_of_ble_eq_true hb16
        have hreal : (16 : ℝ) * (hiClean.mag : ℝ) ≤ (prawitzGridScale : ℝ) := by exact_mod_cast hnat
        have hs16 : s ≤ 1 / 16 := by
          have hhi16 : x.hi.toReal ≤ 1 / 16 := by
            rw [← hhiClean_r, hhiClean_mag, div_le_div_iff₀ hG_pos (by positivity)]
            linarith
          exact hs_hi.trans hhi16
        calc
          |expNegTaylorRem 10 s| ≤ s ^ 10 / ((10 : ℕ).factorial : ℝ) := abs_expNegTaylorRem_le 10 hs0
          _ ≤ (1 / 16 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hs16 10) (by positivity)
          _ ≤ (SInt.mk false 1).toReal := inv_sixteen_pow_10_div_fact_le_ulp
      · rw [Bool.eq_false_iff.mpr hb16]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hb4 : Nat.ble (Nat.mul 4 hiClean.mag) prawitzGridScale = true
        · rw [hb4]; simp only [↓reduceIte]
          have hnat : 4 * hiClean.mag ≤ prawitzGridScale := Nat.le_of_ble_eq_true hb4
          have hreal : (4 : ℝ) * (hiClean.mag : ℝ) ≤ (prawitzGridScale : ℝ) := by exact_mod_cast hnat
          have hs4 : s ≤ 1 / 4 := by
            have hhi4 : x.hi.toReal ≤ 1 / 4 := by
              rw [← hhiClean_r, hhiClean_mag, div_le_div_iff₀ hG_pos (by positivity)]
              linarith
            exact hs_hi.trans hhi4
          calc
            |expNegTaylorRem 14 s| ≤ s ^ 14 / ((14 : ℕ).factorial : ℝ) := abs_expNegTaylorRem_le 14 hs0
            _ ≤ (1 / 4 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hs4 14) (by positivity)
            _ ≤ (SInt.mk false 1).toReal := inv_four_pow_14_div_fact_le_ulp
        · rw [Bool.eq_false_iff.mpr hb4]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hs1 : s ≤ 1 := hs_hi.trans hhi1
          calc
            |expNegTaylorRem 20 s| ≤ s ^ 20 / ((20 : ℕ).factorial : ℝ) := abs_expNegTaylorRem_le 20 hs0
            _ ≤ 1 / ((20 : ℕ).factorial : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_one₀ hs0 hs1) (by positivity)
            _ ≤ (SInt.mk false 1).toReal := inv_fact_20_le_ulp
  have hrem_hi := hrem_bound x.hi.toReal hhi0 le_rfl
  have hrem_lo := hrem_bound x.lo.toReal hlo0 hlo_le_hi
  unfold expNegTaylorRem at hrem_hi hrem_lo
  have hhi_lb := (abs_le.mp hrem_hi).1
  have hlo_ub := (abs_le.mp hrem_lo).2
  unfold DInterval.mem
  rw [SInt.toReal_maxZero, SInt.toReal_sub, SInt.toReal_min, SInt.toReal_add,
    DInterval.toReal_ofNat_hi, Nat.cast_one]
  refine ⟨max_le (Real.exp_pos (-u)).le ?_, le_min ?_ (Real.exp_le_one_iff.mpr (by linarith))⟩
  · have hexp_mono : Real.exp (-x.hi.toReal) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (neg_le_neg hx.2)
    linarith [heHi.1]
  · have hexp_mono : Real.exp (-u) ≤ Real.exp (-x.lo.toReal) :=
      Real.exp_le_exp.mpr (neg_le_neg hx.1)
    linarith [heLo.2]

theorem DInterval.mem_profileA0Checked {a0I : DInterval}
    (h : DInterval.profileA0Checked = some a0I) :
    a0I.mem fourierProfileA0 ∧ 0 < a0I.lo.toReal ∧ a0I.posGuard = true := by
  unfold DInterval.profileA0Checked at h
  cases hsc : DInterval.sinCosChecked (DInterval.ofNat 4) with
  | none => rw [hsc] at h; cases h
  | some sc =>
    rcases sc with ⟨s4, c4⟩
    rw [hsc] at h
    simp (config := { proj := false }) only [DInterval.letForce_eq] at h
    obtain ⟨hden, h⟩ := option_ite_bind_some h
    obtain ⟨ha0, rfl⟩ := option_ite_some h
    have h4 : (DInterval.ofNat 4).mem (4 : ℝ) := by
      simpa using DInterval.mem_ofNat 4
    have hc4 := (DInterval.mem_sinCosChecked hsc h4).2
    have hdenom : (DInterval.sub (DInterval.ofNat 1) c4).mem (1 - Real.cos 4) := by
      simpa using DInterval.mem_sub (DInterval.mem_ofNat 1) hc4
    have hnum : (DInterval.ofURat ⟨1032, 625⟩).mem (16 * fourierProfileA) := by
      have hq := DInterval.mem_ofURat (q := ⟨1032, 625⟩) (by decide)
      have heq : (⟨1032, 625⟩ : URat).toReal = 16 * fourierProfileA := by
        unfold URat.toReal fourierProfileA; norm_num
      rwa [heq] at hq
    have hdiv := DInterval.mem_divPos hden hnum hdenom
    exact ⟨hdiv, (DInterval.posGuard_iff _).mp ha0, ha0⟩

/-! ### 2.4 `Jet2.EnclosesOn` Calculus Combinators -/

theorem Jet2.EnclosesOn.continuousOn {J : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : J.EnclosesOn F a b) : ContinuousOn F (Set.Icc a b) := by
  rcases h with ⟨F₁, _, hF, _, _⟩
  exact fun t ht => (hF t ht).continuousAt.continuousWithinAt

theorem Jet2.EnclosesOn.integrableOn_Ioc {J : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : J.EnclosesOn F a b) : IntegrableOn F (Set.Ioc a b) :=
  h.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem Jet2.EnclosesOn.mem_v {J : Jet2} {F : ℝ → ℝ} {a b t : ℝ}
    (h : J.EnclosesOn F a b) (ht : t ∈ Set.Icc a b) : J.v.mem (F t) := by
  rcases h with ⟨_, _, _, _, hmem⟩
  exact (hmem t ht).1

theorem Jet2.enclosesOn_const {c : DInterval} {y : ℝ} (hc : c.mem y) (a b : ℝ) :
    (Jet2.const c).EnclosesOn (fun _ => y) a b :=
  ⟨fun _ => 0, fun _ => 0,
   fun t _ => hasDerivAt_const t y,
   fun t _ => hasDerivAt_const t 0,
   fun _ _ => ⟨hc, DInterval.mem_zero, DInterval.mem_zero⟩⟩

theorem Jet2.enclosesOn_var {a b : URat} (ha : a.valid = true) (hb : b.valid = true) :
    (Jet2.var a b).EnclosesOn (fun t => t) a.toReal b.toReal := by
  unfold Jet2.var
  exact ⟨fun _ => 1, fun _ => 0,
    fun t _ => hasDerivAt_id' t,
    fun t _ => hasDerivAt_const t 1,
    fun _ ht => ⟨DInterval.mem_hullURat ha hb ht,
      by simpa using DInterval.mem_ofNat 1,
      DInterval.mem_zero⟩⟩

theorem Jet2.enclosesOn_scaleVar {a b c : URat}
    (ha : a.valid = true) (hb : b.valid = true) (hc : c.valid = true) :
    (Jet2.scaleVar a b c).EnclosesOn (fun t => c.toReal * t) a.toReal b.toReal := by
  refine ⟨fun _ => c.toReal, fun _ => 0,
    fun t _ => by simpa using (hasDerivAt_id' t).const_mul c.toReal,
    fun t _ => hasDerivAt_const t c.toReal,
    fun t ht => ⟨?_, DInterval.mem_ofURat hc, DInterval.mem_zero⟩⟩
  have hca_val : (⟨Nat.mul c.num a.num, Nat.mul c.den a.den⟩ : URat).valid = true := by
    unfold URat.valid at hc ha ⊢
    have h1 := Nat.le_of_ble_eq_true hc
    have h2 := Nat.le_of_ble_eq_true ha
    exact Nat.ble_eq_true_of_le (Nat.mul_le_mul h1 h2)
  have hcb_val : (⟨Nat.mul c.num b.num, Nat.mul c.den b.den⟩ : URat).valid = true := by
    unfold URat.valid at hc hb ⊢
    have h1 := Nat.le_of_ble_eq_true hc
    have h2 := Nat.le_of_ble_eq_true hb
    exact Nat.ble_eq_true_of_le (Nat.mul_le_mul h1 h2)
  have hca_eq : (⟨Nat.mul c.num a.num, Nat.mul c.den a.den⟩ : URat).toReal =
      c.toReal * a.toReal := by
    unfold URat.toReal; simp only [nat_mul_def, Nat.cast_mul]; ring
  have hcb_eq : (⟨Nat.mul c.num b.num, Nat.mul c.den b.den⟩ : URat).toReal =
      c.toReal * b.toReal := by
    unfold URat.toReal; simp only [nat_mul_def, Nat.cast_mul]; ring
  refine DInterval.mem_hullURat hca_val hcb_val ?_
  rw [hca_eq, hcb_eq]
  exact ⟨mul_le_mul_of_nonneg_left ht.1 c.toReal_nonneg,
    mul_le_mul_of_nonneg_left ht.2 c.toReal_nonneg⟩

theorem Jet2.enclosesOn_add {A B : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) (hB : B.EnclosesOn G a b) :
    (Jet2.add A B).EnclosesOn (fun t => F t + G t) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  rcases hB with ⟨G₁, G₂, hG, hG₁, hBm⟩
  refine ⟨fun t => F₁ t + G₁ t, fun t => F₂ t + G₂ t,
    fun t ht => (hF t ht).add (hG t ht),
    fun t ht => (hF₁ t ht).add (hG₁ t ht),
    fun t ht => ⟨DInterval.mem_add (hAm t ht).1 (hBm t ht).1,
      DInterval.mem_add (hAm t ht).2.1 (hBm t ht).2.1,
      DInterval.mem_add (hAm t ht).2.2 (hBm t ht).2.2⟩⟩

theorem Jet2.enclosesOn_neg {A : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) :
    (Jet2.neg A).EnclosesOn (fun t => -F t) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  refine ⟨fun t => -F₁ t, fun t => -F₂ t,
    fun t ht => (hF t ht).neg,
    fun t ht => (hF₁ t ht).neg,
    fun t ht => ⟨DInterval.mem_neg (hAm t ht).1,
      DInterval.mem_neg (hAm t ht).2.1,
      DInterval.mem_neg (hAm t ht).2.2⟩⟩

theorem Jet2.enclosesOn_sub {A B : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) (hB : B.EnclosesOn G a b) :
    (Jet2.sub A B).EnclosesOn (fun t => F t - G t) a b := by
  unfold Jet2.sub
  simpa only [sub_eq_add_neg] using Jet2.enclosesOn_add hA (Jet2.enclosesOn_neg hB)

theorem Jet2.enclosesOn_divNat {A : Jet2} {F : ℝ → ℝ} {a b : ℝ} {d : Nat}
    (hA : A.EnclosesOn F a b) (hd : 1 ≤ d) :
    (Jet2.divNat A d).EnclosesOn (fun t => F t / (d : ℝ)) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  refine ⟨fun t => F₁ t / (d : ℝ), fun t => F₂ t / (d : ℝ),
    fun t ht => (hF t ht).div_const (d : ℝ),
    fun t ht => (hF₁ t ht).div_const (d : ℝ),
    fun t ht => ⟨DInterval.mem_divNat (hAm t ht).1 hd,
      DInterval.mem_divNat (hAm t ht).2.1 hd,
      DInterval.mem_divNat (hAm t ht).2.2 hd⟩⟩

theorem Jet2.enclosesOn_mul {A B : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) (hB : B.EnclosesOn G a b) :
    (Jet2.mul A B).EnclosesOn (fun t => F t * G t) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  rcases hB with ⟨G₁, G₂, hG, hG₁, hBm⟩
  refine ⟨fun t => F₁ t * G t + F t * G₁ t,
    fun t => (F₂ t * G t + 2 * (F₁ t * G₁ t)) + F t * G₂ t,
    fun t ht => (hF t ht).mul (hG t ht),
    fun t ht => ?_,
    fun t ht => ?_⟩
  · exact (((hF₁ t ht).mul (hG t ht)).add ((hF t ht).mul (hG₁ t ht))).congr_deriv (by ring)
  · obtain ⟨hFv, hFd, hFdd⟩ := hAm t ht
    obtain ⟨hGv, hGd, hGdd⟩ := hBm t ht
    exact ⟨DInterval.mem_mul hFv hGv,
      DInterval.mem_add (DInterval.mem_mul hFd hGv) (DInterval.mem_mul hFv hGd),
      DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_mul hFdd hGv)
          (by simpa using DInterval.mem_mulNat 2 (DInterval.mem_mul hFd hGd)))
        (DInterval.mem_mul hFv hGdd)⟩

theorem Jet2.enclosesOn_sq {A : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) :
    (Jet2.sq A).EnclosesOn (fun t => F t ^ 2) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  refine ⟨fun t => 2 * (F t * F₁ t),
    fun t => 2 * (F₁ t ^ 2 + F t * F₂ t),
    fun t ht => ((hF t ht).pow 2).congr_deriv (by ring),
    fun t ht => (((hF t ht).mul (hF₁ t ht)).const_mul 2).congr_deriv (by ring),
    fun t ht => ?_⟩
  obtain ⟨hFv, hFd, hFdd⟩ := hAm t ht
  exact ⟨DInterval.mem_sq hFv,
    by simpa [Jet2.sq] using DInterval.mem_mulNat 2 (DInterval.mem_mul hFv hFd),
    by simpa [Jet2.sq] using (DInterval.mem_mulNat 2
      (DInterval.mem_add (DInterval.mem_sq hFd) (DInterval.mem_mul hFv hFdd)))⟩

theorem Jet2.enclosesOn_pow {A : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (hA : A.EnclosesOn F a b) (n : Nat) :
    (Jet2.pow A n).EnclosesOn (fun t => F t ^ n) a b := by
  unfold Jet2.pow
  by_cases hn0 : n = 0
  · subst hn0
    simpa using Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a b
  · rw [nat_beq_false hn0]
    by_cases hn1 : n = 1
    · subst hn1
      simpa using hA
    · rw [nat_beq_false hn1]
      simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_def, nat_mul_def]
      rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
      refine ⟨fun t => (n : ℝ) * F t ^ (n - 1) * F₁ t,
        fun t => ((n * (n - 1) : Nat) : ℝ) * F t ^ (n - 2) * F₁ t ^ 2 +
          (n : ℝ) * F t ^ (n - 1) * F₂ t,
        fun t ht => ((hF t ht).pow n).congr_deriv (by ring),
        fun t ht => ?_,
        fun t ht => ?_⟩
      · have hf1 : HasDerivAt (fun s => F s) (F₁ t) t := hF t ht
        have hp1 : HasDerivAt (fun s => (n : ℝ) * F s ^ (n - 1))
            ((n : ℝ) * (((n - 1 : Nat) : ℝ) * F t ^ (n - 2) * F₁ t)) t := by
          refine ((hasDerivAt_const t (n : ℝ)).mul (hf1.pow (n - 1))).congr_deriv ?_
          rw [show n - 1 - 1 = n - 2 by omega]
          ring
        refine (hp1.mul (hF₁ t ht)).congr_deriv ?_
        push_cast; ring
      · obtain ⟨hFv, hFd, hFdd⟩ := hAm t ht
        have hvn2 : (DInterval.pow A.v (n - 2)).mem (F t ^ (n - 2)) :=
          DInterval.mem_pow hFv (n - 2)
        have hvn1 : (DInterval.mul (DInterval.pow A.v (n - 2)) A.v).mem (F t ^ (n - 1)) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          exact DInterval.mem_mul hvn2 hFv
        have hvn : (DInterval.mul (DInterval.mul (DInterval.pow A.v (n - 2)) A.v) A.v).mem (F t ^ n) := by
          rw [show n = (n - 1) + 1 by omega, pow_succ]
          exact DInterval.mem_mul hvn1 hFv
        have hnVn1 := DInterval.mem_mulNat n hvn1
        have hnn1Vn2 := DInterval.mem_mulNat (n * (n - 1)) hvn2
        exact ⟨hvn,
          DInterval.mem_mul hnVn1 hFd,
          DInterval.mem_add
            (DInterval.mem_mul hnn1Vn2 (DInterval.mem_sq hFd))
            (DInterval.mem_mul hnVn1 hFdd)⟩

theorem Jet2.enclosesOn_invPosChecked {J out : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.invPosChecked J = some out) (hJ : J.EnclosesOn F a b) :
    out.EnclosesOn (fun t => 1 / F t) a b := by
  unfold Jet2.invPosChecked at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  rcases hg with ⟨⟨hg1, hg2⟩, hg3⟩
  rcases hJ with ⟨F₁, F₂, hF, hF₁, hJm⟩
  refine ⟨fun t => -(F₁ t / F t ^ 2),
    fun t => 2 * F₁ t ^ 2 / F t ^ 3 - F₂ t / F t ^ 2,
    fun t ht => ?_,
    fun t ht => ?_,
    fun t ht => ?_⟩
  · have hpos := DInterval.pos_of_posGuard hg1 (hJm t ht).1
    refine ((hF t ht).inv hpos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => one_div (F s)) |>.congr_deriv ?_
    ring
  · have hpos := DInterval.pos_of_posGuard hg1 (hJm t ht).1
    have hne : F t ≠ 0 := hpos.ne'
    have hsq_ne : F t ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hd_quot := (hF₁ t ht).div ((hF t ht).pow 2) hsq_ne
    refine hd_quot.neg.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp [hne]
    ring
  · obtain ⟨hFv, hFd, hFdd⟩ := hJm t ht
    have hvSq := DInterval.mem_sq hFv
    have hvCube : (DInterval.mul (DInterval.sq J.v) J.v).mem (F t ^ 3) := by
      rw [pow_succ _ 2]; exact DInterval.mem_mul hvSq hFv
    have h2d : (DInterval.mulNat 2 (DInterval.sq J.d)).mem (2 * F₁ t ^ 2) := by
      simpa using DInterval.mem_mulNat 2 (DInterval.mem_sq hFd)
    exact ⟨DInterval.mem_invPos hg1 hFv,
      DInterval.mem_neg (DInterval.mem_divPos hg2 hFd hvSq),
      DInterval.mem_sub
        (DInterval.mem_divPos hg3 h2d hvCube)
        (DInterval.mem_divPos hg2 hFdd hvSq)⟩

theorem Jet2.enclosesOn_divPosChecked {A B out : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.divPosChecked A B = some out)
    (hA : A.EnclosesOn F a b) (hB : B.EnclosesOn G a b) :
    out.EnclosesOn (fun t => F t / G t) a b := by
  unfold Jet2.divPosChecked at h
  cases hi : Jet2.invPosChecked B with
  | none => rw [hi] at h; cases h
  | some invB =>
    rw [hi] at h
    injection h with hout
    subst hout
    have hinv := Jet2.enclosesOn_invPosChecked hi hB
    have hfn : (fun t => F t / G t) = (fun t => F t * (1 / G t)) :=
      funext fun t => div_eq_mul_one_div (F t) (G t)
    rw [hfn]
    exact Jet2.enclosesOn_mul hA hinv

theorem Jet2.enclosesOn_sqrtChecked {J out : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.sqrtChecked J = some out) (hJ : J.EnclosesOn F a b) :
    out.EnclosesOn (fun t => Real.sqrt (F t)) a b := by
  unfold Jet2.sqrtChecked at h
  cases hs : DInterval.sqrtCheckedPos J.v with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h
    dsimp only at h
    obtain ⟨hg, rfl⟩ := option_ite_some h
    rw [Bool.and_eq_true] at hg
    rcases hg with ⟨hg2, hg4⟩
    rcases hJ with ⟨F₁, F₂, hF, hF₁, hJm⟩
    refine ⟨fun t => F₁ t / (2 * Real.sqrt (F t)),
      fun t => F₂ t / (2 * Real.sqrt (F t)) - F₁ t ^ 2 / (4 * Real.sqrt (F t) ^ 3),
      fun t ht => ?_,
      fun t ht => ?_,
      fun t ht => ?_⟩
    · obtain ⟨_, _, hpos⟩ := DInterval.mem_sqrtCheckedPos hs (hJm t ht).1
      exact (hF t ht).sqrt hpos.ne'
    · obtain ⟨_, _, hpos⟩ := DInterval.mem_sqrtCheckedPos hs (hJm t ht).1
      have hsq_pos : 0 < Real.sqrt (F t) := Real.sqrt_pos.mpr hpos
      have hd_denom : HasDerivAt (fun s => 2 * Real.sqrt (F s))
          (2 * (F₁ t / (2 * Real.sqrt (F t)))) t :=
        ((hF t ht).sqrt hpos.ne').const_mul 2
      refine ((hF₁ t ht).div hd_denom (by positivity)).congr_deriv ?_
      field_simp [hsq_pos.ne']
      ring
    · obtain ⟨hFv, hFd, hFdd⟩ := hJm t ht
      obtain ⟨hy_mem, _, _⟩ := DInterval.mem_sqrtCheckedPos hs hFv
      have h2y : (DInterval.mulNat 2 y).mem (2 * Real.sqrt (F t)) := by
        simpa using DInterval.mem_mulNat 2 hy_mem
      have hyCube : (DInterval.mul (DInterval.sq y) y).mem (Real.sqrt (F t) ^ 3) := by
        rw [pow_succ _ 2]; exact DInterval.mem_mul (DInterval.mem_sq hy_mem) hy_mem
      have h4y3 : (DInterval.mulNat 4 (DInterval.mul (DInterval.sq y) y)).mem
          (4 * Real.sqrt (F t) ^ 3) := by
        simpa using DInterval.mem_mulNat 4 hyCube
      exact ⟨hy_mem,
        DInterval.mem_divPos hg2 hFd h2y,
        DInterval.mem_sub
          (DInterval.mem_divPos hg2 hFdd h2y)
          (DInterval.mem_divPos hg4 (DInterval.mem_sq hFd) h4y3)⟩

theorem Jet2.enclosesOn_sinCosChecked {J sinJ cosJ : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.sinCosChecked J = some (sinJ, cosJ)) (hJ : J.EnclosesOn F a b) :
    sinJ.EnclosesOn (fun t => Real.sin (F t)) a b ∧
      cosJ.EnclosesOn (fun t => Real.cos (F t)) a b := by
  unfold Jet2.sinCosChecked at h
  cases hsc : DInterval.sinCosChecked J.v with
  | none => rw [hsc] at h; cases h
  | some sc =>
    rcases sc with ⟨s, c⟩
    rw [hsc] at h
    injection h with hpair
    injection hpair with hsJ hcJ
    subst hsJ hcJ
    rcases hJ with ⟨F₁, F₂, hF, hF₁, hJm⟩
    refine ⟨⟨fun t => Real.cos (F t) * F₁ t,
        fun t => -Real.sin (F t) * F₁ t ^ 2 + Real.cos (F t) * F₂ t,
        fun t ht => (hF t ht).sin,
        fun t ht => (((hF t ht).cos.mul (hF₁ t ht))).congr_deriv (by ring),
        fun t ht => ?_⟩,
      ⟨fun t => -Real.sin (F t) * F₁ t,
        fun t => -Real.cos (F t) * F₁ t ^ 2 - Real.sin (F t) * F₂ t,
        fun t ht => (hF t ht).cos,
        fun t ht => (((hF t ht).sin.neg.mul (hF₁ t ht))).congr_deriv (by simp only [Pi.neg_apply]; ring),
        fun t ht => ?_⟩⟩
    · obtain ⟨hFv, hFd, hFdd⟩ := hJm t ht
      obtain ⟨hs_mem, hc_mem⟩ := DInterval.mem_sinCosChecked hsc hFv
      exact ⟨hs_mem,
        DInterval.mem_mul hc_mem hFd,
        DInterval.mem_add
          (DInterval.mem_mul (DInterval.mem_neg hs_mem) (DInterval.mem_sq hFd))
          (DInterval.mem_mul hc_mem hFdd)⟩
    · obtain ⟨hFv, hFd, hFdd⟩ := hJm t ht
      obtain ⟨hs_mem, hc_mem⟩ := DInterval.mem_sinCosChecked hsc hFv
      exact ⟨hc_mem,
        DInterval.mem_mul (DInterval.mem_neg hs_mem) hFd,
        DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_neg hc_mem) (DInterval.mem_sq hFd))
          (DInterval.mem_mul hs_mem hFdd)⟩

theorem Jet2.enclosesOn_expNegUnitChecked {J out : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.expNegUnitChecked J = some out) (hJ : J.EnclosesOn F a b) :
    out.EnclosesOn (fun t => Real.exp (-F t)) a b := by
  unfold Jet2.expNegUnitChecked at h
  cases he : DInterval.expNegUnitChecked J.v with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    injection h with hout
    subst hout
    rcases hJ with ⟨F₁, F₂, hF, hF₁, hJm⟩
    refine ⟨fun t => -Real.exp (-F t) * F₁ t,
      fun t => Real.exp (-F t) * (F₁ t ^ 2 - F₂ t),
      fun t ht => ((hF t ht).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring),
      fun t ht => ((((hF t ht).neg.exp).neg.mul (hF₁ t ht))).congr_deriv
        (by simp only [Pi.neg_apply]; ring),
      fun t ht => ?_⟩
    obtain ⟨hFv, hFd, hFdd⟩ := hJm t ht
    have he_mem := DInterval.mem_expNegUnitChecked he hFv
    exact ⟨he_mem,
      DInterval.mem_mul (DInterval.mem_neg he_mem) hFd,
      DInterval.mem_mul he_mem (DInterval.mem_sub (DInterval.mem_sq hFd) hFdd)⟩

/-! ### 2.5 `cosSubGaussianChecked` Soundness -/

private theorem pow2Nat_eq (k : Nat) : pow2Nat k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    rw [pow2Nat, nat_mul_def, ih, pow_succ']

private theorem cosSubGaussianCoefI_mem (k : Nat) :
    (cosSubGaussianCoefI k).mem
      ((-1 : ℝ) ^ k * (1 / ((2 * k).factorial : ℝ) - 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := by
  unfold cosSubGaussianCoefI
  simp only [nat_mul_def, nat_mod_def, factNat_eq, pow2Nat_eq]
  have hc1_val : (⟨1, (2 * k).factorial⟩ : URat).valid = true :=
    Nat.ble_eq_true_of_le (Nat.factorial_pos (2 * k))
  have hc2_val : (⟨1, 2 ^ k * k.factorial⟩ : URat).valid = true :=
    Nat.ble_eq_true_of_le (Nat.mul_pos (Nat.two_pow_pos k) (Nat.factorial_pos k))
  have hm1 : (DInterval.ofURat ⟨1, (2 * k).factorial⟩).mem (1 / ((2 * k).factorial : ℝ)) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hc1_val
  have hm2 : (DInterval.ofURat ⟨1, 2 ^ k * k.factorial⟩).mem
      (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ))) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hc2_val
  have hdiff := DInterval.mem_sub hm1 hm2
  by_cases hmod : k % 2 = 0
  · rw [nat_beq_true hmod]
    simp only [↓reduceIte]
    have hpow : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hmod)
    simpa [hpow] using hdiff
  · rw [nat_beq_false hmod]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hpow : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow hodd
    simpa [hpow] using DInterval.mem_neg hdiff

private theorem cosSubGaussianCoefVal_eq (k : Nat) :
    cosSubGaussianCoefVal k = cosSubGaussianCoefI k := by
  match k with
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | 0 | 1 | _ + 11 => rfl

private def Jet2.GlobalEncloses (J : Jet2) (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ F₁ F₂ : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt F (F₁ t) t) ∧
    (∀ t : ℝ, HasDerivAt F₁ (F₂ t) t) ∧
    (∀ t ∈ Set.Icc a b, J.v.mem (F t) ∧ J.d.mem (F₁ t) ∧ J.dd.mem (F₂ t))

private theorem globalEncloses_const {c : DInterval} {y : ℝ} (hc : c.mem y) (a b : ℝ) :
    (Jet2.const c).GlobalEncloses (fun _ => y) a b :=
  ⟨fun _ => 0, fun _ => 0,
   fun t => hasDerivAt_const t y,
   fun t => hasDerivAt_const t 0,
   fun _ _ => ⟨hc, DInterval.mem_zero, DInterval.mem_zero⟩⟩

private theorem globalEncloses_scaleVar {a b c : URat}
    (ha : a.valid = true) (hb : b.valid = true) (hc : c.valid = true) :
    (Jet2.scaleVar a b c).GlobalEncloses (fun t => c.toReal * t) a.toReal b.toReal :=
  ⟨fun _ => c.toReal, fun _ => 0,
   fun t => by simpa using (hasDerivAt_id' t).const_mul c.toReal,
   fun t => hasDerivAt_const t c.toReal,
   fun _ ht => ⟨(Jet2.enclosesOn_scaleVar ha hb hc).mem_v ht,
     DInterval.mem_ofURat hc, DInterval.mem_zero⟩⟩

private theorem globalEncloses_add {A B : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (hA : A.GlobalEncloses F a b) (hB : B.GlobalEncloses G a b) :
    (Jet2.add A B).GlobalEncloses (fun t => F t + G t) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  rcases hB with ⟨G₁, G₂, hG, hG₁, hBm⟩
  exact ⟨fun t => F₁ t + G₁ t, fun t => F₂ t + G₂ t,
    fun t => (hF t).add (hG t),
    fun t => (hF₁ t).add (hG₁ t),
    fun t ht => ⟨DInterval.mem_add (hAm t ht).1 (hBm t ht).1,
      DInterval.mem_add (hAm t ht).2.1 (hBm t ht).2.1,
      DInterval.mem_add (hAm t ht).2.2 (hBm t ht).2.2⟩⟩

private theorem globalEncloses_mul {A B : Jet2} {F G : ℝ → ℝ} {a b : ℝ}
    (hA : A.GlobalEncloses F a b) (hB : B.GlobalEncloses G a b) :
    (Jet2.mul A B).GlobalEncloses (fun t => F t * G t) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  rcases hB with ⟨G₁, G₂, hG, hG₁, hBm⟩
  refine ⟨fun t => F₁ t * G t + F t * G₁ t,
    fun t => (F₂ t * G t + 2 * (F₁ t * G₁ t)) + F t * G₂ t,
    fun t => (hF t).mul (hG t),
    fun t => (((hF₁ t).mul (hG t)).add ((hF t).mul (hG₁ t))).congr_deriv (by ring),
    fun t ht => ?_⟩
  obtain ⟨hFv, hFd, hFdd⟩ := hAm t ht
  obtain ⟨hGv, hGd, hGdd⟩ := hBm t ht
  exact ⟨DInterval.mem_mul hFv hGv,
    DInterval.mem_add (DInterval.mem_mul hFd hGv) (DInterval.mem_mul hFv hGd),
    DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul hFdd hGv)
        (by simpa using DInterval.mem_mulNat 2 (DInterval.mem_mul hFd hGd)))
      (DInterval.mem_mul hFv hGdd)⟩

private theorem globalEncloses_sq {A : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (hA : A.GlobalEncloses F a b) :
    (Jet2.sq A).GlobalEncloses (fun t => F t ^ 2) a b := by
  rcases hA with ⟨F₁, F₂, hF, hF₁, hAm⟩
  refine ⟨fun t => 2 * (F t * F₁ t),
    fun t => 2 * (F₁ t ^ 2 + F t * F₂ t),
    fun t => ((hF t).pow 2).congr_deriv (by ring),
    fun t => (((hF t).mul (hF₁ t)).const_mul 2).congr_deriv (by ring),
    fun t ht => ?_⟩
  obtain ⟨hFv, hFd, hFdd⟩ := hAm t ht
  exact ⟨DInterval.mem_sq hFv,
    by simpa [Jet2.sq] using DInterval.mem_mulNat 2 (DInterval.mem_mul hFv hFd),
    by simpa [Jet2.sq] using (DInterval.mem_mulNat 2
      (DInterval.mem_add (DInterval.mem_sq hFd) (DInterval.mem_mul hFv hFdd)))⟩

private def csgCoefReal (k : Nat) : ℝ :=
  (-1 : ℝ) ^ k * (1 / ((2 * k).factorial : ℝ) - 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)))

private theorem cosSubGaussianCoefVal_mem (k : Nat) :
    (cosSubGaussianCoefVal k).mem (csgCoefReal k) := by
  rw [cosSubGaussianCoefVal_eq]
  exact cosSubGaussianCoefI_mem k

private def csgHornerReal (x : ℝ) : Nat → ℝ
  | 0 => csgCoefReal 10
  | k + 1 => csgHornerReal x k * x + csgCoefReal (9 - k)

private theorem cosSubGaussianHornerAux_globalEncloses {u2Jet : Jet2} {G : ℝ → ℝ} {a b : ℝ}
    (hu2 : u2Jet.GlobalEncloses G a b) (m : Nat) :
    (cosSubGaussianHornerAux u2Jet m).GlobalEncloses
      (fun t => csgHornerReal (G t) m) a b := by
  induction m with
  | zero =>
    unfold cosSubGaussianHornerAux csgHornerReal
    exact globalEncloses_const (cosSubGaussianCoefVal_mem 10) a b
  | succ k ih =>
    unfold cosSubGaussianHornerAux csgHornerReal
    simp only [nat_sub_def]
    exact globalEncloses_add (globalEncloses_mul ih hu2)
      (globalEncloses_const (cosSubGaussianCoefVal_mem (9 - k)) a b)

private theorem cosSubGaussianHornerDIAux_mem {u2 : DInterval} {x : ℝ}
    (hu2 : u2.mem x) (m : Nat) :
    (cosSubGaussianHornerDIAux u2 m).mem (csgHornerReal x m) := by
  induction m with
  | zero =>
    unfold cosSubGaussianHornerDIAux csgHornerReal
    exact cosSubGaussianCoefVal_mem 10
  | succ k ih =>
    unfold cosSubGaussianHornerDIAux csgHornerReal
    simp only [nat_sub_def]
    exact DInterval.mem_add (DInterval.mem_mul ih hu2) (cosSubGaussianCoefVal_mem (9 - k))

private theorem csgHornerReal_poly20_eq (u : ℝ) :
    u ^ 4 * csgHornerReal (u ^ 2) 8 = cosSubGaussianPoly20 u := by
  have hc0 : csgCoefReal 0 = 0 := by unfold csgCoefReal; norm_num [Nat.factorial]
  have hc1 : csgCoefReal 1 = 0 := by unfold csgCoefReal; norm_num [Nat.factorial]
  have hpoly : cosSubGaussianPoly20 u = ∑ k ∈ Finset.range 11, csgCoefReal k * u ^ (2 * k) := rfl
  rw [hpoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1]
  dsimp only [csgHornerReal]
  ring

private theorem csgHornerReal_divCube_eq (u : ℝ) :
    2 * (u * csgHornerReal (u ^ 2) 8) = cosSubGaussianDivCubePoly u := by
  have hdiv : cosSubGaussianDivCubePoly u =
      2 * ∑ k ∈ Finset.Icc 2 10, csgCoefReal k * u ^ (2 * k - 3) := rfl
  have hsum_eq :
      ∑ k ∈ Finset.Icc 2 10, csgCoefReal k * u ^ (2 * k - 3) =
        ∑ k ∈ Finset.range 9, csgCoefReal (k + 2) * u ^ (2 * (k + 2) - 3) := by
    have hmap : Finset.Icc 2 10 = (Finset.range 9).image (fun k => k + 2) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
      · rintro ⟨_, _, rfl⟩; omega
    rw [hmap, Finset.sum_image (fun _ _ _ _ hab => by omega)]
  rw [hdiv, hsum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp only [csgHornerReal]
  ring

theorem Jet2.enclosesOn_cosSubGaussianChecked {a b c : URat} {dJet : Jet2} {ordI : DInterval}
    (h : Jet2.cosSubGaussianChecked a b c = some (dJet, ordI)) :
    dJet.EnclosesOn
        (fun t => Real.cos (c.toReal * t) - Real.exp (-(c.toReal * t) ^ 2 / 2))
        a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal, 0 < c.toReal * t →
        ordI.mem (2 * (Real.cos (c.toReal * t) - Real.exp (-(c.toReal * t) ^ 2 / 2)) /
          (c.toReal * t) ^ 3) := by
  unfold Jet2.cosSubGaussianChecked at h
  obtain ⟨hg, hpair⟩ := option_ite_some h
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, _⟩, _⟩, _⟩
  have hc0 : 0 ≤ c.toReal := c.toReal_nonneg
  have ha0 : 0 ≤ a.toReal := a.toReal_nonneg
  set bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
  have hbc_val : bc.valid = true := by
    unfold URat.valid at hb hc ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hc))
  have hbc_eq : bc.toReal = c.toReal * b.toReal := by
    unfold URat.toReal; simp only [bc, nat_mul_def, Nat.cast_mul]; ring
  set F : ℝ → ℝ := fun t => Real.cos (c.toReal * t) - Real.exp (-(c.toReal * t) ^ 2 / 2)
  set F₁ : ℝ → ℝ := fun t =>
    -c.toReal * Real.sin (c.toReal * t) + c.toReal ^ 2 * t * Real.exp (-(c.toReal * t) ^ 2 / 2)
  set F₂ : ℝ → ℝ := fun t =>
    -c.toReal ^ 2 * Real.cos (c.toReal * t) +
      c.toReal ^ 2 * (1 - c.toReal ^ 2 * t ^ 2) * Real.exp (-(c.toReal * t) ^ 2 / 2)
  have hF_d1 : ∀ t : ℝ, HasDerivAt F (F₁ t) t := by
    intro t
    have hlin : HasDerivAt (fun s => c.toReal * s) c.toReal t := by
      simpa using (hasDerivAt_id' t).const_mul c.toReal
    have hcos := hlin.cos
    have harg : HasDerivAt (fun s => -(c.toReal * s) ^ 2 / 2) (-c.toReal ^ 2 * t) t :=
      (((hlin.pow 2).neg).div_const 2).congr_deriv (by ring)
    exact (hcos.sub harg.exp).congr_deriv (by dsimp [F₁]; ring)
  have hF_d2 : ∀ t : ℝ, HasDerivAt F₁ (F₂ t) t := by
    intro t
    have hlin : HasDerivAt (fun s => c.toReal * s) c.toReal t := by
      simpa using (hasDerivAt_id' t).const_mul c.toReal
    have hsin := hlin.sin.const_mul (-c.toReal)
    have harg : HasDerivAt (fun s => -(c.toReal * s) ^ 2 / 2) (-c.toReal ^ 2 * t) t :=
      (((hlin.pow 2).neg).div_const 2).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun s => c.toReal ^ 2 * s) (c.toReal ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (c.toReal ^ 2)
    exact (hsin.add (hlin2.mul harg.exp)).congr_deriv (by dsimp only [F₂]; ring)
  have hu_glob := globalEncloses_scaleVar ha hb hc
  have hu2_glob := globalEncloses_sq hu_glob
  have hp_glob := cosSubGaussianHornerAux_globalEncloses hu2_glob 8
  have hpoly_glob :
      (Jet2.mul (Jet2.sq (Jet2.sq (Jet2.scaleVar a b c)))
        (cosSubGaussianHornerAux (Jet2.sq (Jet2.scaleVar a b c)) 8)).GlobalEncloses
        (fun t => cosSubGaussianPoly20 (c.toReal * t)) a.toReal b.toReal := by
    have hm := globalEncloses_mul (globalEncloses_sq hu2_glob) hp_glob
    have hfn : (fun t => ((c.toReal * t) ^ 2) ^ 2 * csgHornerReal ((c.toReal * t) ^ 2) 8) =
        (fun t => cosSubGaussianPoly20 (c.toReal * t)) :=
      funext fun t => by
        rw [show ((c.toReal * t) ^ 2) ^ 2 = (c.toReal * t) ^ 4 by ring]
        exact csgHornerReal_poly20_eq (c.toReal * t)
    rwa [hfn] at hm
  obtain ⟨P₁, P₂, hP_d1, hP_d2, hPm⟩ := hpoly_glob
  obtain ⟨_, _, _, _, hHorner_m⟩ := hp_glob
  let R₀ : ℝ → ℝ := fun s => F s - cosSubGaussianPoly20 (c.toReal * s)
  have hR_d1 : ∀ s : ℝ, HasDerivAt R₀ (F₁ s - P₁ s) s :=
    fun s => (hF_d1 s).sub (hP_d1 s)
  have hR_d2 : ∀ s : ℝ, HasDerivAt (fun x => F₁ x - P₁ x) (F₂ s - P₂ s) s :=
    fun s => (hF_d2 s).sub (hP_d2 s)
  have hiter1 : ∀ t : ℝ, iteratedDeriv 1 R₀ t = F₁ t - P₁ t := by
    intro t
    rw [iteratedDeriv_one]
    exact (hR_d1 t).deriv
  have hiter2 : ∀ t : ℝ, iteratedDeriv 2 R₀ t = F₂ t - P₂ t := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv R₀ = fun x => F₁ x - P₁ x := funext fun x => (hR_d1 x).deriv
    rw [hfun]
    exact (hR_d2 t).deriv
  have hdenom_eq : ((81749606400 : Nat) : ℝ) = (2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) := by
    norm_num [Nat.factorial]
  have hcI : (DInterval.ofURat c).mem c.toReal := DInterval.mem_ofURat hc
  set uMaxI := DInterval.ofURat bc
  have huMaxI : uMaxI.mem (c.toReal * b.toReal) := by
    simpa only [hbc_eq] using DInterval.mem_ofURat hbc_val
  set uMax19 := DInterval.pow uMaxI 19
  set uMax20 := DInterval.mul uMax19 uMaxI
  set uMax21 := DInterval.mul uMax20 uMaxI
  set uMax22 := DInterval.mul uMax21 uMaxI
  have hu19 : uMax19.mem ((c.toReal * b.toReal) ^ 19) := DInterval.mem_pow huMaxI 19
  have hu20 : uMax20.mem ((c.toReal * b.toReal) ^ 20) := by
    rw [pow_succ _ 19]; exact DInterval.mem_mul hu19 huMaxI
  have hu21 : uMax21.mem ((c.toReal * b.toReal) ^ 21) := by
    rw [pow_succ _ 20]; exact DInterval.mem_mul hu20 huMaxI
  have hu22 : uMax22.mem ((c.toReal * b.toReal) ^ 22) := by
    rw [pow_succ _ 21]; exact DInterval.mem_mul hu21 huMaxI
  refine ⟨⟨F₁, F₂, fun t _ => hF_d1 t, fun t _ => hF_d2 t, fun t ht => ?_⟩,
    fun t ht hct_pos => ?_⟩
  · obtain ⟨hPv, hPd, hPdd⟩ := hPm t ht
    have ht0 : 0 ≤ t := ha0.trans ht.1
    have hct_max : c.toReal * t ≤ c.toReal * b.toReal :=
      mul_le_mul_of_nonneg_left ht.2 hc0
    have he0_mem :
        (DInterval.divNat (DInterval.mulNat 2 uMax22) 81749606400).mem
          (2 * (Nat.descFactorial 22 0 : ℝ) * c.toReal ^ 0 * (c.toReal * b.toReal) ^ (22 - 0) /
            ((2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ))) := by
      have hm := DInterval.mem_divNat
        (by simpa using DInterval.mem_mulNat 2 hu22) (by decide : 1 ≤ 81749606400)
      rw [hdenom_eq] at hm
      simpa [Nat.descFactorial_zero] using hm
    have he1_mem :
        (DInterval.divNat (DInterval.mulNat 44 (DInterval.mul (DInterval.ofURat c) uMax21))
          81749606400).mem
          (2 * (Nat.descFactorial 22 1 : ℝ) * c.toReal ^ 1 * (c.toReal * b.toReal) ^ (22 - 1) /
            ((2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ))) := by
      have hm := DInterval.mem_divNat
        (by simpa using DInterval.mem_mulNat 44 (DInterval.mem_mul hcI hu21))
        (by decide : 1 ≤ 81749606400)
      rw [hdenom_eq] at hm
      have heq : (44 : ℝ) * (c.toReal * (c.toReal * b.toReal) ^ 21) =
          2 * (Nat.descFactorial 22 1 : ℝ) * c.toReal ^ 1 * (c.toReal * b.toReal) ^ (22 - 1) := by
        norm_num [Nat.descFactorial]; ring
      rwa [heq] at hm
    have he2_mem :
        (DInterval.divNat
          (DInterval.mulNat 924 (DInterval.mul (DInterval.sq (DInterval.ofURat c)) uMax20))
          81749606400).mem
          (2 * (Nat.descFactorial 22 2 : ℝ) * c.toReal ^ 2 * (c.toReal * b.toReal) ^ (22 - 2) /
            ((2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ))) := by
      have hm := DInterval.mem_divNat
        (by simpa using DInterval.mem_mulNat 924 (DInterval.mem_mul (DInterval.mem_sq hcI) hu20))
        (by decide : 1 ≤ 81749606400)
      rw [hdenom_eq] at hm
      have heq : (924 : ℝ) * (c.toReal ^ 2 * (c.toReal * b.toReal) ^ 20) =
          2 * (Nat.descFactorial 22 2 : ℝ) * c.toReal ^ 2 * (c.toReal * b.toReal) ^ (22 - 2) := by
        norm_num [Nat.descFactorial]; ring
      rwa [heq] at hm
    have hb0 := (abs_iteratedDeriv_cosSubGaussian_rem_le (j := 0) (by decide) hc0 ht0 hct_max).trans he0_mem.2
    have hb1 := (abs_iteratedDeriv_cosSubGaussian_rem_le (j := 1) (by decide) hc0 ht0 hct_max).trans he1_mem.2
    have hb2 := (abs_iteratedDeriv_cosSubGaussian_rem_le (j := 2) (by decide) hc0 ht0 hct_max).trans he2_mem.2
    rw [iteratedDeriv_zero] at hb0
    change |R₀ t| ≤ _ at hb0
    change |iteratedDeriv 1 R₀ t| ≤ _ at hb1
    change |iteratedDeriv 2 R₀ t| ≤ _ at hb2
    rw [hiter1 t] at hb1
    rw [hiter2 t] at hb2
    let e0 := (DInterval.divNat (DInterval.mulNat 2 uMax22) 81749606400).hi
    let e1 := (DInterval.divNat
      (DInterval.mulNat 44 (DInterval.mul (DInterval.ofURat c) uMax21)) 81749606400).hi
    let e2 := (DInterval.divNat
      (DInterval.mulNat 924 (DInterval.mul (DInterval.sq (DInterval.ofURat c)) uMax20))
      81749606400).hi
    have hr0 : (⟨SInt.negate e0, e0⟩ : DInterval).mem (R₀ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp hb0
    have hr1 : (⟨SInt.negate e1, e1⟩ : DInterval).mem (F₁ t - P₁ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp hb1
    have hr2 : (⟨SInt.negate e2, e2⟩ : DInterval).mem (F₂ t - P₂ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp hb2
    have hv := DInterval.mem_add hPv hr0
    have hd := DInterval.mem_add hPd hr1
    have hdd := DInterval.mem_add hPdd hr2
    dsimp only [R₀, cosSubGaussianPoly20] at hv
    rw [add_sub_cancel] at hv hd hdd
    dsimp only [e0, e1, e2] at hv hd hdd
    exact ⟨hv, hd, hdd⟩
  · have hu_mem : (Jet2.scaleVar a b c).v.mem (c.toReal * t) :=
      (Jet2.enclosesOn_scaleVar ha hb hc).mem_v ht
    have hp_mem := (hHorner_m t ht).1
    have hdiv_poly :
        (DInterval.mulNat 2
          (DInterval.mul (Jet2.scaleVar a b c).v
            (cosSubGaussianHornerAux (Jet2.sq (Jet2.scaleVar a b c)) 8).v)).mem
          (cosSubGaussianDivCubePoly (c.toReal * t)) := by
      rw [← csgHornerReal_divCube_eq (c.toReal * t)]
      simpa using DInterval.mem_mulNat 2 (DInterval.mem_mul hu_mem hp_mem)
    have heDiv_mem :
        (DInterval.divNat (DInterval.mulNat 4 uMax19) 81749606400).mem
          (4 * (c.toReal * b.toReal) ^ 19 / ((2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ))) := by
      have hm := DInterval.mem_divNat
        (by simpa using DInterval.mem_mulNat 4 hu19) (by decide : 1 ≤ 81749606400)
      rwa [hdenom_eq] at hm
    have hct_max : c.toReal * t ≤ c.toReal * b.toReal :=
      mul_le_mul_of_nonneg_left ht.2 hc0
    have hb_div :=
      (abs_two_mul_cosSubGaussian_div_cube_rem_le ⟨hct_pos, hct_max⟩).trans heDiv_mem.2
    let eDiv := (DInterval.divNat (DInterval.mulNat 4 uMax19) 81749606400).hi
    have hr_div : (⟨SInt.negate eDiv, eDiv⟩ : DInterval).mem
        (2 * (Real.cos (c.toReal * t) - Real.exp (-(c.toReal * t) ^ 2 / 2)) / (c.toReal * t) ^ 3 -
          cosSubGaussianDivCubePoly (c.toReal * t)) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp hb_div
    simpa only [add_sub_cancel] using DInterval.mem_add hdiv_poly hr_div

theorem DInterval.mem_cosSubGaussianMidChecked {mid c : URat} {out : DInterval}
    (h : DInterval.cosSubGaussianMidChecked mid c = some out) :
    out.mem (Real.cos (c.toReal * mid.toReal) - Real.exp (-(c.toReal * mid.toReal) ^ 2 / 2)) := by
  unfold DInterval.cosSubGaussianMidChecked at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨hmid, hc⟩, _⟩
  set mc : URat := ⟨Nat.mul mid.num c.num, Nat.mul mid.den c.den⟩
  have hmc_val : mc.valid = true := by
    unfold URat.valid at hmid hc ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hmid) (Nat.le_of_ble_eq_true hc))
  have hmc_eq : mc.toReal = c.toReal * mid.toReal := by
    unfold URat.toReal; simp only [mc, nat_mul_def, Nat.cast_mul]; ring
  set u := c.toReal * mid.toReal
  set uI := DInterval.ofURat mc
  have huI : uI.mem u := by simpa only [hmc_eq] using DInterval.mem_ofURat hmc_val
  have hu2 : (DInterval.sq uI).mem (u ^ 2) := DInterval.mem_sq huI
  have hu4 : (DInterval.sq (DInterval.sq uI)).mem (u ^ 4) := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact DInterval.mem_sq hu2
  have hpI := cosSubGaussianHornerDIAux_mem hu2 8
  have hpoly : (DInterval.mul (DInterval.sq (DInterval.sq uI))
      (cosSubGaussianHornerDIAux (DInterval.sq uI) 8)).mem (cosSubGaussianPoly20 u) := by
    rw [← csgHornerReal_poly20_eq u]
    exact DInterval.mem_mul hu4 hpI
  have hdenom_eq : ((81749606400 : Nat) : ℝ) = (2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) := by
    norm_num [Nat.factorial]
  have he0_mem :
      (DInterval.divNat (DInterval.mulNat 2 (DInterval.pow uI 22)) 81749606400).mem
        (2 * (Nat.descFactorial 22 0 : ℝ) * c.toReal ^ 0 * u ^ (22 - 0) /
          ((2 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ))) := by
    have hm := DInterval.mem_divNat
      (by simpa using DInterval.mem_mulNat 2 (DInterval.mem_pow huI 22))
      (by decide : 1 ≤ 81749606400)
    rw [hdenom_eq] at hm
    simpa [Nat.descFactorial_zero] using hm
  have hb0 := (abs_iteratedDeriv_cosSubGaussian_rem_le (j := 0) (by decide)
    c.toReal_nonneg mid.toReal_nonneg (le_rfl : c.toReal * mid.toReal ≤ u)).trans he0_mem.2
  rw [iteratedDeriv_zero] at hb0
  let e0 := (DInterval.divNat (DInterval.mulNat 2 (DInterval.pow uI 22)) 81749606400).hi
  have hr0 : (⟨SInt.negate e0, e0⟩ : DInterval).mem
      (Real.cos u - Real.exp (-u ^ 2 / 2) - cosSubGaussianPoly20 u) := by
    dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp hb0
  have hv := DInterval.mem_add hpoly hr0
  simpa only [add_sub_cancel] using hv

/-! ### 2.6 Kernel 2-Jet Builders and Endpoint / Sharpened Tail Soundness -/

theorem Jet2.enclosesOn_cotDefChecked {X out : Jet2} {f : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.cotDefChecked X = some out) (hX : X.EnclosesOn f a b) :
    out.EnclosesOn (fun t => cotDefReal (f t)) a b ∧
      ∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ 1 := by
  unfold Jet2.cotDefChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  rw [Bool.and_eq_true] at hg
  have h1 : (Jet2.const (DInterval.ofNat 1)).EnclosesOn (fun _ => (1 : ℝ)) a b :=
    Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a b
  have h3 : (Jet2.const (DInterval.ofNat 3)).EnclosesOn (fun _ => (3 : ℝ)) a b :=
    Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 3) a b
  have hden := Jet2.enclosesOn_mul h3
    (Jet2.enclosesOn_sub h1 (Jet2.enclosesOn_divNat (d := 6) (Jet2.enclosesOn_sq hX) (by decide)))
  have hquot := Jet2.enclosesOn_divPosChecked h hX hden
  have hcot_fn : (fun t => cotDefReal (f t)) =
      (fun t => f t / (3 * (1 - f t ^ 2 / (6 : Nat)))) := by
    ext t; unfold cotDefReal; norm_num
  rw [hcot_fn]
  refine ⟨hquot, fun t ht => ?_⟩
  have hfv := hX.mem_v ht
  have hlo0 : 0 ≤ X.v.lo.toReal := (DInterval.nonnegGuard_iff X.v).mp hg.1
  have hhi1 : X.v.hi.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le X.v.hi (DInterval.ofNat 1).hi).mp hg.2
    rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
  exact ⟨hlo0.trans hfv.1, hfv.2.trans hhi1⟩

theorem DInterval.mem_cotDefChecked {x out : DInterval} {u : ℝ}
    (h : DInterval.cotDefChecked x = some out) (hx : x.mem u) :
    out.mem (cotDefReal u) ∧ 0 ≤ u ∧ u ≤ 1 := by
  unfold DInterval.cotDefChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  dsimp only at h
  obtain ⟨hden_pos, rfl⟩ := option_ite_some h
  rw [Bool.and_eq_true] at hg
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have hden := DInterval.mem_mul h3
    (DInterval.mem_sub h1 (DInterval.mem_divNat (DInterval.mem_sq hx) (by decide : 1 ≤ 6)))
  have hquot := DInterval.mem_divPos hden_pos hx hden
  have hcot_eq : u / (3 * (1 - u ^ 2 / (6 : Nat))) = cotDefReal u := by
    unfold cotDefReal; norm_num
  rw [hcot_eq] at hquot
  have hlo0 : 0 ≤ x.lo.toReal := (DInterval.nonnegGuard_iff x).mp hg.1
  have hhi1 : x.hi.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le x.hi (DInterval.ofNat 1).hi).mp hg.2
    rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
  exact ⟨hquot, hlo0.trans hx.1, hx.2.trans hhi1⟩

theorem Jet2.enclosesOn_kernelModeMajorant {a b : URat} {mode : KernelMode} {KJet : Jet2}
    (h : Jet2.kernelModeChecked a b mode = some KJet) :
    KJet.EnclosesOn (kernelModeMajorant mode) a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal, ‖prawitzKernelK2 t‖ ≤ kernelModeMajorant mode t := by
  unfold Jet2.kernelModeChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨ha_pos, hb_lt1⟩, _⟩
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have hb_val : b.valid = true := b.valid_of_ltVal_one hb_lt1
  have hb_lt_one : b.toReal < 1 := by
    have hlt := b.toReal_lt_of_ltVal hb_val (by decide) hb_lt1
    simpa [URat.toReal] using hlt
  have htJet : (Jet2.var a b).EnclosesOn (fun t => t) a.toReal b.toReal :=
    Jet2.enclosesOn_var ha_val hb_val
  have hone_mem : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpi_mem : DInterval.pi.mem Real.pi := DInterval.mem_pi
  have hinvPi_mem : DInterval.invPiVal.mem (1 / Real.pi) := DInterval.mem_invPiVal
  generalize Jet2.var a b = tJet at h htJet
  generalize DInterval.ofNat 1 = oneI at h hone_mem
  generalize DInterval.pi = piI at h hpi_mem
  generalize DInterval.invPiVal = invPiI at h hinvPi_mem
  have honeJet : (Jet2.const oneI).EnclosesOn (fun _ => (1 : ℝ)) a.toReal b.toReal :=
    Jet2.enclosesOn_const hone_mem a.toReal b.toReal
  have hrJet := Jet2.enclosesOn_sub honeJet htJet
  have hpiJet := Jet2.enclosesOn_const hpi_mem a.toReal b.toReal
  cases mode with
  | exact =>
    dsimp (config := { proj := false }) only at h
    cases hsc : Jet2.sinCosChecked (Jet2.mul (Jet2.const piI) tJet) with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨sJet, cJet⟩
      rw [hsc] at h
      dsimp (config := { proj := false }) only at h
      cases hq : Jet2.divPosChecked (Jet2.mul (Jet2.sub (Jet2.const oneI) tJet) cJet) sJet with
      | none => rw [hq] at h; cases h
      | some quotJet =>
        rw [hq] at h
        dsimp (config := { proj := false }) only at h
        obtain ⟨hsJet, hcJet⟩ := Jet2.enclosesOn_sinCosChecked hsc (Jet2.enclosesOn_mul hpiJet htJet)
        have hinvPi := Jet2.enclosesOn_const hinvPi_mem a.toReal b.toReal
        have hquot := Jet2.enclosesOn_divPosChecked hq (Jet2.enclosesOn_mul hrJet hcJet) hsJet
        have hkJet := Jet2.enclosesOn_add hquot hinvPi
        have hrad := Jet2.enclosesOn_add (Jet2.enclosesOn_sq hrJet) (Jet2.enclosesOn_sq hkJet)
        have hK := Jet2.enclosesOn_sqrtChecked h hrad
        refine ⟨hK, fun t _ => ?_⟩
        dsimp only [kernelModeMajorant]
        rw [Complex.norm_eq_sqrt_sq_add_sq, prawitzKernelK2_re, prawitzKernelK2_im]
        unfold prawitzCotReal
        rw [mul_div_assoc]
  | upper =>
    dsimp (config := { proj := false }) only at h
    obtain ⟨_, h⟩ := option_ite_bind_some h
    cases hcot : Jet2.cotDefChecked (Jet2.mul (Jet2.const piI) (Jet2.sub (Jet2.const oneI) tJet)) with
    | none => rw [hcot] at h; cases h
    | some cotJet =>
      rw [hcot] at h
      dsimp (config := { proj := false }) only at h
      cases hsq : Jet2.sqrtChecked (Jet2.add (Jet2.const oneI) (Jet2.sq cotJet)) with
      | none => rw [hsq] at h; cases h
      | some sqJet =>
        rw [hsq] at h
        dsimp (config := { proj := false }) only at h
        injection h with hKJet
        obtain ⟨hcot_enc, hcot_dom⟩ :=
          Jet2.enclosesOn_cotDefChecked hcot (Jet2.enclosesOn_mul hpiJet hrJet)
        have hsq_enc := Jet2.enclosesOn_sqrtChecked hsq
          (Jet2.enclosesOn_add honeJet (Jet2.enclosesOn_sq hcot_enc))
        have hK := Jet2.enclosesOn_mul hrJet hsq_enc
        rw [← hKJet]
        refine ⟨hK, fun t ht => ?_⟩
        dsimp only [kernelModeMajorant]
        have ht_lt1 : t < 1 := ht.2.trans_lt hb_lt_one
        have hr_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
        rw [norm_prawitzKernelK2_eq_of_ne_one ht_lt1.ne, abs_of_pos hr_pos]
        have hpir_mem : Real.pi * (1 - t) ∈ Set.Ioc 0 1 :=
          ⟨mul_pos Real.pi_pos hr_pos, (hcot_dom t ht).2⟩
        obtain ⟨hnn, hmid, _⟩ := cotSurplus_bounds_on_Ioc_one hpir_mem
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr_pos.le
        exact add_le_add_right (pow_le_pow_left₀ hnn hmid 2) 1

theorem DInterval.mem_kernelModeMidChecked {mid : URat} {mode : KernelMode} {out : DInterval}
    (h : DInterval.kernelModeMidChecked mid mode = some out) :
    out.mem (kernelModeMajorant mode mid.toReal) := by
  unfold DInterval.kernelModeMidChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  rw [Bool.and_eq_true] at hg
  have hmid_val : mid.valid = true := mid.valid_of_pos hg.1
  have htI : (DInterval.ofURat mid).mem mid.toReal := DInterval.mem_ofURat hmid_val
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpi : DInterval.pi.mem Real.pi := DInterval.mem_pi
  have hinvPi : DInterval.invPiVal.mem (1 / Real.pi) := DInterval.mem_invPiVal
  generalize DInterval.ofURat mid = tI at h htI
  generalize DInterval.ofNat 1 = oneI at h hone
  generalize DInterval.pi = piI at h hpi
  generalize DInterval.invPiVal = invPiI at h hinvPi
  have hrI := DInterval.mem_sub hone htI
  cases mode with
  | exact =>
    dsimp only at h
    cases hsc : DInterval.sinCosChecked (DInterval.mul piI tI) with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨sI, cI⟩
      rw [hsc] at h
      dsimp only at h
      obtain ⟨hs_pos, h⟩ := option_ite_bind_some h
      obtain ⟨hs_mem, hc_mem⟩ := DInterval.mem_sinCosChecked hsc (DInterval.mem_mul hpi htI)
      have hkI := DInterval.mem_add
        (DInterval.mem_divPos hs_pos (DInterval.mem_mul hrI hc_mem) hs_mem) hinvPi
      have hrad := DInterval.mem_add (DInterval.mem_sq hrI) (DInterval.mem_sq hkI)
      exact (DInterval.mem_sqrtCheckedPos h hrad).1
  | upper =>
    dsimp only at h
    obtain ⟨_, h⟩ := option_ite_bind_some h
    cases hcot : DInterval.cotDefChecked (DInterval.mul piI (DInterval.sub oneI tI)) with
    | none => rw [hcot] at h; cases h
    | some cotI =>
      rw [hcot] at h
      dsimp only at h
      cases hsq : DInterval.sqrtCheckedPos (DInterval.add oneI (DInterval.sq cotI)) with
      | none => rw [hsq] at h; cases h
      | some sqI =>
        rw [hsq] at h
        injection h with hout
        subst hout
        have hcot_mem := (DInterval.mem_cotDefChecked hcot (DInterval.mem_mul hpi hrI)).1
        have hsq_mem := (DInterval.mem_sqrtCheckedPos hsq
          (DInterval.mem_add hone (DInterval.mem_sq hcot_mem))).1
        exact DInterval.mem_mul hrI hsq_mem

theorem Jet2.enclosesOn_kernelModeChecked {a b : URat} {mode : KernelMode} {KJet : Jet2}
    (h : Jet2.kernelModeChecked a b mode = some KJet) :
    ∃ FK : ℝ → ℝ, KJet.EnclosesOn FK a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal, ‖prawitzKernelK2 t‖ ≤ FK t :=
  ⟨kernelModeMajorant mode, Jet2.enclosesOn_kernelModeMajorant h⟩

theorem Jet2.enclosesOn_kernelNormalCorrMajorant {a b : URat} {CJet : Jet2}
    (h : Jet2.kernelNormalCorrChecked a b = some CJet) :
    CJet.EnclosesOn kernelNormalCorrMajorant a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal,
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ kernelNormalCorrMajorant t := by
  unfold Jet2.kernelNormalCorrChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨ha_pos, hb_lt1⟩, _⟩
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have hb_val : b.valid = true := b.valid_of_ltVal_one hb_lt1
  have ha_pos_r : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hb_lt_one : b.toReal < 1 := by
    have hlt := b.toReal_lt_of_ltVal hb_val (by decide) hb_lt1
    simpa [URat.toReal] using hlt
  have htJet := Jet2.enclosesOn_var ha_val hb_val
  have hone_mem : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpi_mem : DInterval.pi.mem Real.pi := DInterval.mem_pi
  dsimp (config := { proj := false }) only at h
  generalize Jet2.var a b = tJet at h htJet
  generalize DInterval.ofNat 1 = oneI at h hone_mem
  generalize DInterval.pi = piI at h hpi_mem
  have honeJet : (Jet2.const oneI).EnclosesOn (fun _ => (1 : ℝ)) a.toReal b.toReal :=
    Jet2.enclosesOn_const hone_mem a.toReal b.toReal
  have hrJet := Jet2.enclosesOn_sub honeJet htJet
  have hpiJet := Jet2.enclosesOn_const hpi_mem a.toReal b.toReal
  cases hcot : Jet2.cotDefChecked (Jet2.mul (Jet2.const piI) tJet) with
  | none => rw [hcot] at h; cases h
  | some cotJet =>
    rw [hcot] at h
    dsimp (config := { proj := false }) only at h
    cases hsq : Jet2.sqrtChecked (Jet2.add (Jet2.const oneI) (Jet2.sq cotJet)) with
    | none => rw [hsq] at h; cases h
    | some sqJet =>
      rw [hsq] at h
      dsimp (config := { proj := false }) only at h
      injection h with hCJet
      obtain ⟨hcot_enc, hcot_dom⟩ :=
        Jet2.enclosesOn_cotDefChecked hcot (Jet2.enclosesOn_mul hpiJet htJet)
      have hsq_enc := Jet2.enclosesOn_sqrtChecked hsq
        (Jet2.enclosesOn_add honeJet (Jet2.enclosesOn_sq hcot_enc))
      have hC := Jet2.enclosesOn_mul hrJet hsq_enc
      rw [← hCJet]
      refine ⟨hC, fun t ht => ?_⟩
      dsimp only [kernelNormalCorrMajorant]
      have ht_pos : 0 < t := ha_pos_r.trans_le ht.1
      have ht_lt1 : t < 1 := ht.2.trans_lt hb_lt_one
      have hr_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      rw [norm_prawitzKernelK2_sub_I_div_eq ht_pos.ne', abs_of_pos hr_pos]
      have hpit_mem : Real.pi * t ∈ Set.Ioc 0 1 :=
        ⟨mul_pos Real.pi_pos ht_pos, (hcot_dom t ht).2⟩
      obtain ⟨hnn, hmid, _⟩ := cotSurplus_bounds_on_Ioc_one hpit_mem
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr_pos.le
      exact add_le_add_right (pow_le_pow_left₀ hnn hmid 2) 1

theorem DInterval.mem_kernelNormalCorrMidChecked {mid : URat} {out : DInterval}
    (h : DInterval.kernelNormalCorrMidChecked mid = some out) :
    out.mem (kernelNormalCorrMajorant mid.toReal) := by
  unfold DInterval.kernelNormalCorrMidChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  rw [Bool.and_eq_true] at hg
  have hmid_val : mid.valid = true := mid.valid_of_pos hg.1
  have htI : (DInterval.ofURat mid).mem mid.toReal := DInterval.mem_ofURat hmid_val
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpi : DInterval.pi.mem Real.pi := DInterval.mem_pi
  dsimp only at h
  generalize DInterval.ofURat mid = tI at h htI
  generalize DInterval.ofNat 1 = oneI at h hone
  generalize DInterval.pi = piI at h hpi
  have hrI := DInterval.mem_sub hone htI
  cases hcot : DInterval.cotDefChecked (DInterval.mul piI tI) with
  | none => rw [hcot] at h; cases h
  | some cotI =>
    rw [hcot] at h
    dsimp only at h
    cases hsq : DInterval.sqrtCheckedPos (DInterval.add oneI (DInterval.sq cotI)) with
    | none => rw [hsq] at h; cases h
    | some sqI =>
      rw [hsq] at h
      injection h with hout
      subst hout
      have hcot_mem := (DInterval.mem_cotDefChecked hcot (DInterval.mem_mul hpi htI)).1
      have hsq_mem := (DInterval.mem_sqrtCheckedPos hsq
        (DInterval.mem_add hone (DInterval.mem_sq hcot_mem))).1
      exact DInterval.mem_mul hrI hsq_mem

theorem Jet2.enclosesOn_kernelNormalCorrChecked {a b : URat} {CJet : Jet2}
    (h : Jet2.kernelNormalCorrChecked a b = some CJet) :
    ∃ FC : ℝ → ℝ, CJet.EnclosesOn FC a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal,
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ FC t :=
  ⟨kernelNormalCorrMajorant, Jet2.enclosesOn_kernelNormalCorrMajorant h⟩

theorem le_of_endpointLUpperChecked {n : Nat} {rhoHi c eps : URat} {out : SInt}
    (h : endpointLUpperChecked n rhoHi c eps = some out) :
    prawitzEndpointL n rhoHi.toReal c.toReal eps.toReal ≤ out.toReal ∧
      Real.pi * eps.toReal ≤ 1 := by
  unfold endpointLUpperChecked at h
  simp (config := { proj := false }) only [SInt.letForce_eq] at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hr, hc⟩, heps⟩, hpieps⟩, h3pi⟩, h4pi⟩
  have hpi := DInterval.mem_pi
  have hepsI := DInterval.mem_ofURat heps
  have hrI := DInterval.mem_ofURat hr
  have hcI := DInterval.mem_ofURat hc
  have hpieps_mem := DInterval.mem_mul hpi hepsI
  have hpieps_le1 : Real.pi * eps.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le _ (DInterval.ofNat 1).hi).mp hpieps
    rw [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
    exact hpieps_mem.2.trans hble
  have h3pi_mem : (DInterval.mul (DInterval.ofNat 3) DInterval.pi).mem (3 * Real.pi) :=
    DInterval.mem_mul (by simpa using DInterval.mem_ofNat 3) hpi
  have h4pi_mem : (DInterval.mul (DInterval.ofNat 4) DInterval.pi).mem (4 * Real.pi) :=
    DInterval.mem_mul (by simpa using DInterval.mem_ofNat 4) hpi
  have ht1a := DInterval.mem_divNat (DInterval.mem_pow hepsI 4) (by decide : 1 ≤ 4)
  have ht1b := DInterval.mem_divPos h3pi (DInterval.mem_pow hepsI 3) h3pi_mem
  have hp1 := DInterval.mem_mul
    (DInterval.mem_divNat (DInterval.mem_mul hrI (DInterval.mem_pow hcI 3)) (by decide : 1 ≤ 6))
    (DInterval.mem_add ht1a ht1b)
  have ht2a := DInterval.mem_divNat (DInterval.mem_pow hepsI 5) (by decide : 1 ≤ 5)
  have ht2b := DInterval.mem_divPos h4pi (DInterval.mem_pow hepsI 4) h4pi_mem
  have hp2 := DInterval.mem_mul
    (DInterval.mem_divNat (DInterval.mem_pow hcI 4) (by decide : 1 ≤ 8))
    (DInterval.mem_add ht2a ht2b)
  have hres := DInterval.mem_mul (DInterval.mem_ofNat n) (DInterval.mem_add hp1 hp2)
  have heq : (n : ℝ) *
      ((rhoHi.toReal * c.toReal ^ 3 / (6 : Nat) *
          (eps.toReal ^ 4 / (4 : Nat) + eps.toReal ^ 3 / (3 * Real.pi))) +
        (c.toReal ^ 4 / (8 : Nat) *
          (eps.toReal ^ 5 / (5 : Nat) + eps.toReal ^ 4 / (4 * Real.pi)))) =
      prawitzEndpointL n rhoHi.toReal c.toReal eps.toReal := by
    unfold prawitzEndpointL; norm_num
  rw [heq] at hres
  exact ⟨hres.2, hpieps_le1⟩

theorem le_of_endpointNUpperChecked {eps : URat} {out : SInt}
    (h : endpointNUpperChecked eps = some out) :
    prawitzEndpointN eps.toReal ≤ out.toReal ∧ Real.pi * eps.toReal ≤ 1 := by
  unfold endpointNUpperChecked at h
  simp (config := { proj := false }) only [SInt.letForce_eq] at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  rw [Bool.and_eq_true] at hg
  have hpi := DInterval.mem_pi
  have hepsI := DInterval.mem_ofURat hg.1
  have hpieps_mem := DInterval.mem_mul hpi hepsI
  have hpieps_le1 : Real.pi * eps.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le _ (DInterval.ofNat 1).hi).mp hg.2
    rw [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
    exact hpieps_mem.2.trans hble
  have hres := DInterval.mem_add hepsI
    (DInterval.mem_divNat (DInterval.mem_mul hpi (DInterval.mem_sq hepsI)) (by decide : 1 ≤ 2))
  have heq : eps.toReal + Real.pi * eps.toReal ^ 2 / (2 : Nat) = prawitzEndpointN eps.toReal := by
    unfold prawitzEndpointN; norm_num
  rw [heq] at hres
  exact ⟨hres.2, hpieps_le1⟩

theorem le_of_endpointHUpperChecked {eps : URat} {out : SInt}
    (h : endpointHUpperChecked eps = some out) :
    prawitzEndpointH eps.toReal ≤ out.toReal ∧ Real.pi * eps.toReal ≤ 1 := by
  unfold endpointHUpperChecked at h
  simp (config := { proj := false }) only [SInt.letForce_eq] at h
  obtain ⟨hg, rfl⟩ := option_ite_some h
  rw [Bool.and_eq_true] at hg
  have hpi := DInterval.mem_pi
  have hepsI := DInterval.mem_ofURat hg.1
  have hpieps_mem := DInterval.mem_mul hpi hepsI
  have hpieps_le1 : Real.pi * eps.toReal ≤ 1 := by
    have hble := (SInt.ble_iff_toReal_le _ (DInterval.ofNat 1).hi).mp hg.2
    rw [DInterval.toReal_ofNat_hi, Nat.cast_one] at hble
    exact hpieps_mem.2.trans hble
  have hres := DInterval.mem_add
    (DInterval.mem_divNat (DInterval.mem_sq hepsI) (by decide : 1 ≤ 2))
    (DInterval.mem_divNat (DInterval.mem_mul hpi (DInterval.mem_pow hepsI 3)) (by decide : 1 ≤ 3))
  have heq : eps.toReal ^ 2 / (2 : Nat) + Real.pi * eps.toReal ^ 3 / (3 : Nat) =
      prawitzEndpointH eps.toReal := by
    unfold prawitzEndpointH; norm_num
  rw [heq] at hres
  exact ⟨hres.2, hpieps_le1⟩

theorem le_of_sharpenedTailUpperChecked {n : Nat} {c tau : URat} {out : SInt}
    (h : sharpenedTailUpperChecked n c tau = some out) :
    let a := (n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2
    (Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2)) / (2 * Real.pi) ≤ out.toReal ∧
      expIntegralE1 a / (2 * Real.pi) ≤ out.toReal := by
  let aR : ℝ := (n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2
  have hexpA_eq : Real.exp (-((c.toReal * tau.toReal) ^ 2 / 2)) ^ n = Real.exp (-aR) := by
    rw [← Real.exp_nat_mul]
    exact congrArg Real.exp (by dsimp only [aR]; ring)
  have ha_eq : (n : ℝ) * ((c.toReal * tau.toReal) ^ 2 / 2) = aR := by
    dsimp only [aR]; ring
  unfold sharpenedTailUpperChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨hn1, hc_pos⟩, htau_pos⟩
  have hc_val : c.valid = true := c.valid_of_pos hc_pos
  have htau_val : tau.valid = true := tau.valid_of_pos htau_pos
  have hu_val : (⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ : URat).valid = true := by
    unfold URat.valid at hc_val htau_val ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hc_val) (Nat.le_of_ble_eq_true htau_val))
  have hu_eq : (⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ : URat).toReal =
      c.toReal * tau.toReal := by
    unfold URat.toReal; simp only [nat_mul_def, Nat.cast_mul]; ring
  have hu_mem : (DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩).mem
      (c.toReal * tau.toReal) := by
    simpa only [hu_eq] using DInterval.mem_ofURat hu_val
  have hn_mem : (DInterval.ofNat n).mem (n : ℝ) := DInterval.mem_ofNat n
  have hone_mem : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have htwo_mem : (DInterval.ofNat 2).mem (2 : ℝ) := by simpa using DInterval.mem_ofNat 2
  have hpi_mem : DInterval.pi.mem Real.pi := DInterval.mem_pi
  generalize DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ = uI at h hu_mem
  generalize DInterval.ofNat n = nI at h hn_mem
  generalize DInterval.ofNat 1 = oneI at h hone_mem
  generalize DInterval.ofNat 2 = twoI at h htwo_mem
  generalize DInterval.pi = piI at h hpi_mem
  dsimp (config := { proj := false }) only at h
  cases he1 : DInterval.expNegUnitChecked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => rw [he1] at h; cases h
  | some e1 =>
    rw [he1] at h
    simp (config := { proj := false }) only [DInterval.letForce_eq, SInt.letForce_eq] at h
    obtain ⟨hg2, hout⟩ := option_ite_some h
    simp only [Bool.and_eq_true] at hg2
    rcases hg2 with ⟨⟨ha_posG, ha1_posG⟩, h2pi_posG⟩
    have hhalf_mem : (DInterval.divNat (DInterval.sq uI) 2).mem ((c.toReal * tau.toReal) ^ 2 / 2) := by
      simpa using DInterval.mem_divNat (DInterval.mem_sq hu_mem) (by decide : 1 ≤ 2)
    have he1_mem := DInterval.mem_expNegUnitChecked he1 hhalf_mem
    have hexpA_mem : (DInterval.pow e1 n).mem (Real.exp (-aR)) := by
      rw [← hexpA_eq]
      exact DInterval.mem_pow he1_mem n
    have ha_mem : (DInterval.mul nI (DInterval.divNat (DInterval.sq uI) 2)).mem aR := by
      rw [← ha_eq]
      exact DInterval.mem_mul hn_mem hhalf_mem
    have ha1_mem := DInterval.mem_sq (DInterval.mem_add ha_mem hone_mem)
    have h2pi_mem : (DInterval.mul twoI piI).mem (2 * Real.pi) :=
      DInterval.mem_mul htwo_mem hpi_mem
    have hbr_mem := DInterval.mem_sub
      (DInterval.mem_invPos ha_posG ha_mem)
      (DInterval.mem_invPos ha1_posG ha1_mem)
    have hres_mem := DInterval.mem_divPos h2pi_posG
      (DInterval.mem_mul hexpA_mem hbr_mem) h2pi_mem
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hn1)
    have hc_r : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
    have htau_r : 0 < tau.toReal := tau.toReal_pos_of_pos htau_pos
    have ha_pos : 0 < aR := by dsimp only [aR]; positivity
    have hE1 : expIntegralE1 aR / (2 * Real.pi) ≤
        (Real.exp (-aR) * (1 / aR - 1 / (aR + 1) ^ 2)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (expIntegralE1_le_sharpened ha_pos) (by positivity)
    have hub : (Real.exp (-aR) * (1 / aR - 1 / (aR + 1) ^ 2)) / (2 * Real.pi) ≤ out.toReal := by
      rw [← hout]
      exact hres_mem.2
    exact ⟨hub, hE1.trans hub⟩

end

end BerryEsseen
