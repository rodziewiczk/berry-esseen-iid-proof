module

public import BerryEsseen.Certificates.DirectSupportChecker

/-!
# Executable Certificate Definitions for Published Count Panel `n5.count-002` (`panel039`)

Implements the pure `Bool` / `Nat` / `URat` / `SRat` / `SInt` / `DInterval` data structures
and straight-line witness checker (`checkPanel039Forest`) for the published `n = 5` count panel
`n5.count-002` (`B0`, `index = 39`, `p ∈ [39 / 100, 2 / 5]`, `ρ ∈ [1, 11 / 10]`).

All real soundness theorems are proved in `BerryEsseen.Certificates.FiveCount002Certs`, the
archived 6-root, 464-node, 235-leaf subdivision forest is verified via `prawitz_kernel_rfl` in
`BerryEsseen.Certificates.Data.FiveCount002Forest`, and end-to-end panel entry from an attaining
maximizer `(P, H)` is established in `BerryEsseen.Probability.FiveCount002Entry`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Signed Rational Endpoints (`SRat`) and Strict Kernel Evaluation Helpers -/

/-- Exact signed rational `(if neg then -num else num) / den` using only `Bool` and `Nat`. -/
structure SRat where
  neg : Bool
  num : Nat
  den : Nat
deriving Repr, DecidableEq

/-- Denominator positivity guard `1 ≤ q.den`. -/
@[inline] def SRat.valid (q : SRat) : Bool :=
  Nat.ble 1 q.den

/-- Real value `(if q.neg then -(q.num / q.den) else q.num / q.den)`. -/
noncomputable def SRat.toReal (q : SRat) : ℝ :=
  if q.neg then -((q.num : ℝ) / (q.den : ℝ)) else (q.num : ℝ) / (q.den : ℝ)

/-- Embeds an unsigned `URat` as a nonnegative `SRat`. -/
@[inline] def SRat.ofURat (q : URat) : SRat :=
  ⟨false, q.num, q.den⟩

/-- Exact cross-multiplied value equality on `SRat` (`-0 == +0`). -/
def SRat.eqVal (a b : SRat) : Bool :=
  if Nat.beq a.num 0 && Nat.beq b.num 0 then true
  else if Bool.beq a.neg b.neg then
    Nat.beq (Nat.mul a.num b.den) (Nat.mul b.num a.den)
  else false

/-- Exact cross-multiplied total order `a.toReal ≤ b.toReal` (`-0 == +0`). -/
def SRat.leVal (a b : SRat) : Bool :=
  if Nat.beq a.num 0 && Nat.beq b.num 0 then true
  else if a.neg then
    if b.neg then Nat.ble (Nat.mul b.num a.den) (Nat.mul a.num b.den) else true
  else
    if b.neg then false else Nat.ble (Nat.mul a.num b.den) (Nat.mul b.num a.den)

/-- Exact cross-multiplied strict order `a.toReal < b.toReal`. -/
@[inline] def SRat.ltVal (a b : SRat) : Bool :=
  !SRat.leVal b a

/-- Outward `2^60`-grid enclosure of a signed rational `q : SRat`. -/
@[inline] def DInterval.ofSRat (q : SRat) : DInterval :=
  let u := DInterval.ofURat ⟨q.num, q.den⟩
  if q.neg then DInterval.neg u else u

/-- Exact grid magnitude `|a.toReal|`. -/
@[inline] def SInt.absVal (a : SInt) : SInt :=
  ⟨false, a.mag⟩

/-- Strict C++ kernel `Nat` evaluator collapsing ASTs to `LitVal::Nat`. -/
def forceCountNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

@[simp] theorem forceCountNat_eq {α : Type} (n : Nat) (f : Nat → α) :
    forceCountNat n f = f n := by
  cases n <;> rfl

/-- Strict C++ kernel `Bool` evaluator discarding thunk DAGs. -/
def forceCountBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  cond b (f true) (f false)

@[simp] theorem forceCountBool_eq {α : Type} (b : Bool) (f : Bool → α) :
    forceCountBool b f = f b := by
  cases b <;> rfl

/-- Strict C++ kernel `SInt` evaluator collapsing to a flat constructor. -/
def forceCountSInt {α : Type} (s : SInt) (f : SInt → α) : α :=
  forceCountBool s.neg fun ng =>
    forceCountNat s.mag fun mg =>
      f ⟨ng, mg⟩

@[simp] theorem forceCountSInt_eq {α : Type} (s : SInt) (f : SInt → α) :
    forceCountSInt s f = f s := by
  rcases s with ⟨ng, mg⟩
  simp [forceCountSInt]

/-- Strict C++ kernel `DInterval` evaluator collapsing both endpoints to flat literals. -/
def forceCountDI {α : Type} (d : DInterval) (f : DInterval → α) : α :=
  forceCountSInt d.lo fun lo =>
    forceCountSInt d.hi fun hi =>
      f ⟨lo, hi⟩

@[simp] theorem forceCountDI_eq {α : Type} (d : DInterval) (f : DInterval → α) :
    forceCountDI d f = f d := by
  rcases d with ⟨lo, hi⟩
  simp [forceCountDI]

/-! ## 2. Transcendental & Constant Enclosures (`expPos64Checked`, `sigma10DI`, `sqrt5DI`, `quarticKDI`) -/

/-- Outward `2^60` enclosure of `Real.exp u` on `u ∈ [0, 64]` via `exp(u) = (1 / exp(-u / 64))^64`. -/
def expPos64Checked (uI : DInterval) : Option DInterval :=
  match DInterval.expNegUnitChecked (DInterval.divNat uI 64) with
  | none => none
  | some eNeg =>
    if eNeg.posGuard then
      let inv0 := DInterval.invPos eNeg
      let e1 := DInterval.sq inv0
      let e2 := DInterval.sq e1
      let e3 := DInterval.sq e2
      let e4 := DInterval.sq e3
      let e5 := DInterval.sq e4
      forceCountDI (DInterval.sq e5) fun out => some out
    else none

/-- Upper bound `SInt` on `Real.exp x` for all `x` enclosed by `xI` (`|x| ≤ 64`). -/
def expHiChecked (xI : DInterval) : Option SInt :=
  let hiPt : DInterval := ⟨xI.hi, xI.hi⟩
  if SInt.ble SInt.zero xI.hi then
    match expPos64Checked hiPt with
    | none => none
    | some e => some e.hi
  else
    let negPt : DInterval := ⟨SInt.negate xI.hi, SInt.negate xI.hi⟩
    match expNeg64Checked negPt with
    | none => none
    | some e => some e.hi

/-- Pre-evaluated `2^60` enclosure of `√10`. -/
def sigma10DI : DInterval :=
  match DInterval.sqrtChecked (DInterval.ofNat 10) with
  | some d => d
  | none => DInterval.zero

/-- Pre-evaluated `2^60` enclosure of `√5`. -/
def sqrt5DI : DInterval :=
  match DInterval.sqrtChecked (DInterval.ofNat 5) with
  | some d => d
  | none => DInterval.zero

/-- Pre-evaluated `2^60` enclosure of `outgoingQuarticK = 9 / 4 + 3 * √3 / 2`. -/
def quarticKDI : DInterval :=
  match DInterval.sqrtChecked (DInterval.ofNat 3) with
  | some s3 =>
    DInterval.add (DInterval.ofURat ⟨9, 4⟩) (DInterval.divNat (DInterval.mulNat 3 s3) 2)
  | none => DInterval.ofNat 1

/-- Lower bound `SInt` on `gaussianCDF (num / √den)` for all `num` in `numI` and `den` in `denI`. -/
def normalLowerDI (numI denI : DInterval) : Option SInt :=
  match DInterval.sqrtChecked denI with
  | none => none
  | some sr =>
    if sr.posGuard then
      if SInt.ble SInt.zero numI.lo then
        let srHiPt : DInterval := ⟨sr.hi, sr.hi⟩
        if srHiPt.posGuard then
          let u := DInterval.divPos ⟨numI.lo, numI.lo⟩ srHiPt
          let uLo := SInt.maxZero u.lo
          match gaussCDFNonnegChecked ⟨uLo, uLo⟩ with
          | none => none
          | some c => some c.lo
        else none
      else
        let negLo := SInt.negate numI.lo
        let u := DInterval.divPos ⟨negLo, negLo⟩ ⟨sr.lo, sr.lo⟩
        match gaussCDFNonnegChecked ⟨u.hi, u.hi⟩ with
        | none => none
        | some c => some (DInterval.sub (DInterval.ofNat 1) c).lo
    else none

/-! ## 3. Degree-4 Bernstein, Binomial Mass, and Quadratic/Cubic/Inward Helpers -/

/-- Degree-4 `DInterval` polynomial `c0 + c1 x + c2 x^2 + c3 x^3 + c4 x^4`. -/
structure Coeffs5DI where
  c0 : DInterval
  c1 : DInterval
  c2 : DInterval
  c3 : DInterval
  c4 : DInterval
deriving Repr, DecidableEq

/-- Five `SInt` Bernstein upper control points `(b0, b1, b2, b3, b4)`. -/
structure Coeffs5SInt where
  b0 : SInt
  b1 : SInt
  b2 : SInt
  b3 : SInt
  b4 : SInt
deriving Repr, DecidableEq

/-- Computes `(min_i b_i.lo, (b_0.hi, ..., b_4.hi))` for the degree-4 Bernstein expansion of `c`
on `[ulI, uhI]` using pure `DInterval` operations. -/
def bernstein4BoundsDI (c : Coeffs5DI) (ulI uhI : DInterval) : SInt × Coeffs5SInt :=
  let w := DInterval.sub uhI ulI
  let w2 := DInterval.sq w
  let w3 := DInterval.mul w2 w
  let w4 := DInterval.sq w2
  let u1 := ulI
  let u2 := DInterval.sq ulI
  let u3 := DInterval.mul u2 ulI
  let u4 := DInterval.sq u2
  let a0 := DInterval.add
    (DInterval.add (DInterval.add (DInterval.add c.c0 (DInterval.mul c.c1 u1))
      (DInterval.mul c.c2 u2)) (DInterval.mul c.c3 u3)) (DInterval.mul c.c4 u4)
  let a1 := DInterval.mul w
    (DInterval.add (DInterval.add (DInterval.add c.c1
      (DInterval.mulNat 2 (DInterval.mul c.c2 u1)))
      (DInterval.mulNat 3 (DInterval.mul c.c3 u2)))
      (DInterval.mulNat 4 (DInterval.mul c.c4 u3)))
  let a2 := DInterval.mul w2
    (DInterval.add (DInterval.add c.c2 (DInterval.mulNat 3 (DInterval.mul c.c3 u1)))
      (DInterval.mulNat 6 (DInterval.mul c.c4 u2)))
  let a3 := DInterval.mul w3
    (DInterval.add c.c3 (DInterval.mulNat 4 (DInterval.mul c.c4 u1)))
  let a4 := DInterval.mul w4 c.c4
  let b0 := a0
  let b1 := DInterval.add a0 (DInterval.divNat a1 4)
  let b2 := DInterval.add (DInterval.add a0 (DInterval.divNat a1 2)) (DInterval.divNat a2 6)
  let b3 := DInterval.add
    (DInterval.add (DInterval.add a0 (DInterval.divNat (DInterval.mulNat 3 a1) 4))
      (DInterval.divNat a2 2)) (DInterval.divNat a3 4)
  let b4 := DInterval.add (DInterval.add (DInterval.add (DInterval.add a0 a1) a2) a3) a4
  let minLo := SInt.min (SInt.min (SInt.min (SInt.min b0.lo b1.lo) b2.lo) b3.lo) b4.lo
  (minLo, ⟨b0.hi, b1.hi, b2.hi, b3.hi, b4.hi⟩)

/-- Indexed lookup into `Coeffs5SInt` (`i = 0..4`). -/
def Coeffs5SInt.get (v : Coeffs5SInt) : Nat → SInt
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | _ => v.b4

/-- Outward `DInterval` enclosure of `signBinomWeight 5 p j = C(5, j) p^j (1 - p)^(5 - j)`. -/
def binom5TermDI (pI : DInterval) (j : Nat) : DInterval :=
  let one := DInterval.ofNat 1
  DInterval.mulNat (Nat.choose 5 j)
    (DInterval.mul (DInterval.pow pI j) (DInterval.pow (DInterval.sub one pI) (Nat.sub 5 j)))

/-- Outward `(lo, hi)` bounds on `signBinomWeight 5 p j` across `p ∈ [pl, pu]`. -/
def binom5MassBoundsDI (pl pu : URat) (j : Nat) : SInt × SInt :=
  let va := binom5TermDI (DInterval.ofURat pl) j
  let vb := binom5TermDI (DInterval.ofURat pu) j
  let lo := SInt.min va.lo vb.lo
  let hi0 := SInt.max va.hi vb.hi
  let mode : URat := ⟨j, 5⟩
  let hi :=
    if URat.leVal pl mode && URat.leVal mode pu then
      SInt.max hi0 (binom5TermDI (DInterval.ofURat mode) j).hi
    else hi0
  (lo, hi)

/-- Accumulator `∑_{r = 0}^{cnt - 1} (binom5TermDI plI r).hi` bounding `signBinomCDF 5 k p` on `[pl, pu]`. -/
def binom5CumHiAux (plI : DInterval) : Nat → SInt
  | 0 => SInt.zero
  | r + 1 => SInt.add (binom5CumHiAux plI r) (binom5TermDI plI r).hi

/-- Outward `DInterval` enclosure of `∑_{r = 0}^{cnt - 1} signBinomWeight 5 pm r`. -/
def binom5CdfMidAux (pmI : DInterval) : Nat → DInterval
  | 0 => DInterval.zero
  | r + 1 => DInterval.add (binom5CdfMidAux pmI r) (binom5TermDI pmI r)

/-- Minimum lower bound `SInt` on `inwardConcaveF a b = a + b - a^2 - b^2 - a*b` over
`(a, b) ∈ [l0, u0] × [l1, u1]` with `a + b ≤ d` (`0 ≤ l0 ≤ u0`, `0 ≤ l1 ≤ u1`, `l0 + l1 ≤ d < 1`). -/
def inwardPolyLoPt (aS bS : SInt) : SInt :=
  let a : DInterval := ⟨aS, aS⟩
  let b : DInterval := ⟨bS, bS⟩
  (DInterval.sub (DInterval.sub (DInterval.sub (DInterval.add a b) (DInterval.sq a))
    (DInterval.sq b)) (DInterval.mul a b)).lo

def inwardMinCandsLo : List (SInt × SInt) → Option SInt
  | [] => none
  | (a, b) :: rest =>
    let v := inwardPolyLoPt a b
    match inwardMinCandsLo rest with
    | none => some v
    | some m => some (SInt.min v m)

def inwardMinDI (l0 u0 l1 u1 d : SInt) : Option SInt :=
  let oneS := (DInterval.ofNat 1).lo
  if SInt.ble SInt.zero l0 && SInt.ble l0 u0 &&
     SInt.ble SInt.zero l1 && SInt.ble l1 u1 &&
     SInt.ble (SInt.add l0 l1) d && SInt.blt d oneS then
    if SInt.ble (SInt.add d (SInt.add l0 l1)) oneS then
      some (SInt.maxZero (inwardPolyLoPt l0 l1))
    else
      let c0 := if SInt.ble (SInt.add l0 l1) d then [(l0, l1)] else []
      let c1 := if SInt.ble (SInt.add l0 u1) d then (l0, u1) :: c0 else c0
      let c2 := if SInt.ble (SInt.add u0 l1) d then (u0, l1) :: c1 else c1
      let c3 := if SInt.ble (SInt.add u0 u1) d then (u0, u1) :: c2 else c2
      let bAtL0 := SInt.sub d l0
      let c4 := if SInt.ble l1 bAtL0 && SInt.ble bAtL0 u1 then (l0, bAtL0) :: c3 else c3
      let bAtU0 := SInt.sub d u0
      let c5 := if SInt.ble l1 bAtU0 && SInt.ble bAtU0 u1 then (u0, bAtU0) :: c4 else c4
      let aAtL1 := SInt.sub d l1
      let c6 := if SInt.ble l0 aAtL1 && SInt.ble aAtL1 u0 then (aAtL1, l1) :: c5 else c5
      let aAtU1 := SInt.sub d u1
      let c7 := if SInt.ble l0 aAtU1 && SInt.ble aAtU1 u0 then (aAtU1, u1) :: c6 else c6
      match inwardMinCandsLo c7 with
      | none => none
      | some m => some (SInt.maxZero m)
  else none

/-- Termwise box lower bound `SInt` on `supportGapDefect P` over `[l0, u0] × [l1, u1] ∩ {a0 + a1 ≤ d}`. -/
def boxSharpLowerDI (plI puI vlI vhI sI s0I s1I : DInterval)
    (l0 u0 l1 u1 d : SInt) : Option SInt :=
  match inwardMinDI l0 u0 l1 u1 d with
  | none => none
  | some fMin =>
    let one := DInterval.ofNat 1
    let ss : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
    let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
    let plLo : DInterval := ⟨plI.lo, plI.lo⟩
    let u0Pt : DInterval := ⟨u0, u0⟩
    let u1Pt : DInterval := ⟨u1, u1⟩
    let c0 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ss (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 7)) u0Pt)
    let c1 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ss one))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 5)) u1Pt)
    if SInt.ble SInt.zero c0.lo && SInt.ble SInt.zero c1.lo &&
       SInt.ble u0 (DInterval.mulNat 3 plLo).lo &&
       SInt.ble u1 (DInterval.mulNat 3 qLo).lo &&
       (u0Pt.posGuard || Nat.beq s0I.lo.mag 0) &&
       (u1Pt.posGuard || Nat.beq s1I.lo.mag 0) then
      let s0l : DInterval := ⟨s0I.lo, s0I.lo⟩
      let s1l : DInterval := ⟨s1I.lo, s1I.lo⟩
      let r0 := if u0Pt.posGuard then DInterval.divPos (DInterval.sq s0l) u0Pt else DInterval.zero
      let r1 := if u1Pt.posGuard then DInterval.divPos (DInterval.sq s1l) u1Pt else DInterval.zero
      let coBin : Coeffs5DI :=
        ⟨DInterval.zero,
         DInterval.sub ss one,
         DInterval.sub (DInterval.neg (DInterval.mulNat 3 ss)) (DInterval.ofNat 3),
         DInterval.add (DInterval.mulNat 4 ss) (DInterval.ofNat 10),
         DInterval.sub (DInterval.neg (DInterval.mulNat 2 ss)) (DInterval.ofNat 6)⟩
      let (binLo, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
      let raw := DInterval.add
        (DInterval.add
          (DInterval.add ⟨binLo, binLo⟩
            (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨fMin, fMin⟩))
          (DInterval.mul plLo
            (DInterval.add (DInterval.mul s1l c1) (DInterval.mul (DInterval.sub ss one) r1))))
        (DInterval.mul qLo
          (DInterval.add (DInterval.mul s0l c0) (DInterval.mul (DInterval.add ss one) r0)))
      let rawPosS := SInt.maxZero raw.lo
      let h2Hi := DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩
      match DInterval.sqrtChecked (DInterval.pow h2Hi 3) with
      | none => none
      | some h3Hi =>
        let h3Pt : DInterval := ⟨h3Hi.hi, h3Hi.hi⟩
        if h3Pt.posGuard then
          some (DInterval.divPos ⟨rawPosS, rawPosS⟩ h3Pt).lo
        else none
    else none

/-- Verified sequence of `boxSharpLowerDI` upper-endpoint cuts `(isA1, mid)`. -/
def applySharpCutsDI (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 d dCap : SInt) : SInt → SInt → List (Bool × SInt) → Option (SInt × SInt)
  | a0Cur, a1Cur, [] => some (a0Cur, a1Cur)
  | a0Cur, a1Cur, (isA1, mid) :: rest =>
    if isA1 then
      if SInt.ble l1 mid && SInt.ble mid a1Cur then
        match boxSharpLowerDI plI puI vlI vhI sI s0I s1I a0l a0Cur mid a1Cur d with
        | none => none
        | some vBsl =>
          if SInt.blt dCap vBsl then
            applySharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 d dCap a0Cur mid rest
          else none
      else none
    else
      if SInt.ble a0l mid && SInt.ble mid a0Cur then
        match boxSharpLowerDI plI puI vlI vhI sI s0I s1I mid a0Cur l1 a1Cur d with
        | none => none
        | some vBsl =>
          if SInt.blt dCap vBsl then
            applySharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 d dCap mid a1Cur rest
          else none
      else none

/-- Phase-quadratic cap record `(A, Fplus, Fminus, Qbudget)` from `panel039.json`. -/
structure Panel039QuadSpec where
  a : URat
  fPlus : URat
  fMinus : URat
  qBudget : URat
deriving Repr, DecidableEq

/-- The six archived phase-quadratic caps of `n5.count-002` (`panel039.json`). -/
def panel039QuadSpecs : List Panel039QuadSpec :=
  [ ⟨⟨860947, 1000000⟩, ⟨424183, 500000⟩, ⟨1056083, 1000000⟩, ⟨96327, 200000⟩⟩
  , ⟨⟨190411, 200000⟩, ⟨424183, 500000⟩, ⟨1056083, 1000000⟩, ⟨26657, 50000⟩⟩
  , ⟨⟨430659, 500000⟩, ⟨848391, 1000000⟩, ⟨1056449, 1000000⟩, ⟨771, 1600⟩⟩
  , ⟨⟨5953, 6250⟩, ⟨848391, 1000000⟩, ⟨1056449, 1000000⟩, ⟨133351, 250000⟩⟩
  , ⟨⟨406057, 500000⟩, ⟨849867, 1000000⟩, ⟨215643, 200000⟩, ⟨99227, 200000⟩⟩
  , ⟨⟨449659, 500000⟩, ⟨849867, 1000000⟩, ⟨215643, 200000⟩, ⟨54909, 100000⟩⟩
  ]

/-- Evaluates an upper bound on `A + f * x - Q * x^2` over `x ∈ [l, h]` (`0 ≤ l ≤ h`, `Q > 0`)
via completing the square `A + f^2 / (4 Q) - Q (x - f / (2 Q))^2`. -/
def evalConcaveQuadHiDI (aU fU qU : URat) (l h : SInt) : Option SInt :=
  let aI := DInterval.ofURat aU
  let fI := DInterval.ofURat fU
  let qI := DInterval.ofURat qU
  let twoQ := DInterval.mulNat 2 qI
  let fourQ := DInterval.mulNat 4 qI
  if twoQ.posGuard && fourQ.posGuard then
    let vI := DInterval.divPos fI twoQ
    if SInt.ble h vI.lo then
      let xPt : DInterval := ⟨h, h⟩
      some (DInterval.sub (DInterval.add aI (DInterval.mul fI xPt))
        (DInterval.mul qI (DInterval.sq xPt))).hi
    else if SInt.ble vI.hi l then
      let xPt : DInterval := ⟨l, l⟩
      some (DInterval.sub (DInterval.add aI (DInterval.mul fI xPt))
        (DInterval.mul qI (DInterval.sq xPt))).hi
    else
      some (DInterval.add aI (DInterval.divPos (DInterval.sq fI) fourQ)).hi
  else none

def evalQuadSpecHiDI (q : Panel039QuadSpec) (hI : DInterval) : Option SInt :=
  if q.a.valid && q.fPlus.valid && q.fMinus.valid && q.qBudget.pos then
    let posOpt : Option SInt :=
      if SInt.ble SInt.zero hI.hi then
        evalConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi
      else none
    let negHi := SInt.negate hI.lo
    let negOpt : Option SInt :=
      if SInt.ble SInt.zero negHi then
        evalConcaveQuadHiDI q.a q.fMinus q.qBudget (SInt.maxZero (SInt.negate hI.hi)) negHi
      else none
    match posOpt, negOpt with
    | some p, some n => some (SInt.max p n)
    | some p, none => some p
    | none, some n => some n
    | none, none => none
  else none

def maxQuadSpecsHiDI (hI : DInterval) : List Panel039QuadSpec → Option SInt
  | [] => none
  | [q] => evalQuadSpecHiDI q hI
  | q :: rest =>
    match evalQuadSpecHiDI q hI, maxQuadSpecsHiDI hI rest with
    | some v1, some v2 => some (SInt.max v1 v2)
    | _, _ => none

/-- Upper bound `SInt` on `min (1199477 / 500000) ((15000 / (997 * 5)) * panel039QuadMax H)`. -/
def quadraticCapPanel039DI (hI : DInterval) : Option SInt :=
  match maxQuadSpecsHiDI hI panel039QuadSpecs with
  | none => none
  | some bestQ =>
    let dCap := (DInterval.ofURat ⟨1199477, 500000⟩).hi
    let scaled := (DInterval.mul (DInterval.ofURat ⟨15000, 4985⟩) ⟨bestQ, bestQ⟩).hi
    some (SInt.min dCap scaled)

/-- Lower bound `SInt` on `w^2 / a - a * w` across `w ∈ [sI.lo, sI.hi]` (`0 ≤ a`). -/
def boundedCubicLoDI (sI : DInterval) (aS : SInt) : Option SInt :=
  if SInt.blt aS SInt.zero then none
  else if Nat.beq aS.mag 0 then
    if SInt.ble sI.hi SInt.zero then some SInt.zero else none
  else
    let aPt : DInterval := ⟨aS, aS⟩
    if aPt.posGuard then
      let a2Half := DInterval.divNat (DInterval.sq aPt) 2
      if SInt.ble sI.hi a2Half.lo then
        let xPt : DInterval := ⟨sI.hi, sI.hi⟩
        some (DInterval.sub (DInterval.divPos (DInterval.sq xPt) aPt) (DInterval.mul aPt xPt)).lo
      else if SInt.ble a2Half.hi sI.lo then
        let xPt : DInterval := ⟨sI.lo, sI.lo⟩
        some (DInterval.sub (DInterval.divPos (DInterval.sq xPt) aPt) (DInterval.mul aPt xPt)).lo
      else
        some (DInterval.neg (DInterval.divNat (DInterval.pow aPt 3) 4)).lo
    else none

/-- Upper bound `SInt` on `O * w - w^2 / O` across `w ∈ [sI.lo, sI.hi]` (`0 ≤ O`). -/
def cubicUpperHiDI (sI : DInterval) (oS : SInt) : Option SInt :=
  if SInt.blt oS SInt.zero then none
  else if Nat.beq oS.mag 0 then
    if SInt.ble sI.hi SInt.zero then some SInt.zero else none
  else
    let oPt : DInterval := ⟨oS, oS⟩
    if oPt.posGuard then
      let o2Half := DInterval.divNat (DInterval.sq oPt) 2
      if SInt.ble sI.hi o2Half.lo then
        let xPt : DInterval := ⟨sI.hi, sI.hi⟩
        some (DInterval.sub (DInterval.mul oPt xPt) (DInterval.divPos (DInterval.sq xPt) oPt)).hi
      else if SInt.ble o2Half.hi sI.lo then
        let xPt : DInterval := ⟨sI.lo, sI.lo⟩
        some (DInterval.sub (DInterval.mul oPt xPt) (DInterval.divPos (DInterval.sq xPt) oPt)).hi
      else
        some (DInterval.divNat (DInterval.pow oPt 3) 4).hi
    else none

/-! ## 4. Incoming Per-Count Hybrid Envelope & Centered Binomial–Gaussian MVT Bound -/

/-- Upper bound `SInt` on `(1 + r0 * (1 - α))^(5 - j) * (1 + r1 * α)^j` over `α ∈ [alI.lo, ahI.hi]`. -/
def maxMgfHiDI (j : Nat) (r0S r1S : SInt) (alI ahI : DInterval) : SInt :=
  let r0 : DInterval := ⟨r0S, r0S⟩
  let r1 : DInterval := ⟨r1S, r1S⟩
  let one := DInterval.ofNat 1
  let evalAt (aa : DInterval) : SInt :=
    (DInterval.mul
      (DInterval.pow (DInterval.add one (DInterval.mul r0 (DInterval.sub one aa))) (Nat.sub 5 j))
      (DInterval.pow (DInterval.add one (DInterval.mul r1 aa)) j)).hi
  let baseHi := SInt.max (evalAt alI) (evalAt ahI)
  if r0.posGuard && r1.posGuard then
    let den := DInterval.mulNat 5 (DInterval.mul r0 r1)
    if den.posGuard then
      let num := DInterval.sub
        (DInterval.mul (DInterval.mulNat j r1) (DInterval.add one r0))
        (DInterval.mulNat (Nat.sub 5 j) r0)
      let st := DInterval.divPos num den
      if SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi then
        SInt.max baseHi (evalAt ⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩)
      else baseHi
    else SInt.max baseHi (evalAt ⟨alI.lo, ahI.hi⟩)
  else baseHi

/-- Precomputed incoming Chernoff parameter tuple `(z, r0, r1, fl, fh)`. -/
structure IncMgfProd where
  z : Nat
  r0 : SInt
  r1 : SInt
  fl : SInt
  fh : SInt
deriving Repr, DecidableEq

def buildIncProductsDI (hiI qLo plLo o0 a1 ulI uhI : DInterval) : List Nat → Option (List IncMgfProd)
  | [] => some []
  | z :: zs =>
    match buildIncProductsDI hiI qLo plLo o0 a1 ulI uhI zs with
    | none => none
    | some rest =>
      let zO0 := DInterval.mulNat z o0
      let za1 := DInterval.mulNat z a1
      let cap50 := (DInterval.ofNat 50).lo
      if SInt.ble cap50 (SInt.max zO0.hi za1.hi) then
        some rest
      else
        let den0 := DInterval.mul (DInterval.mulNat 5 qLo) (DInterval.sq o0)
        if !den0.posGuard then none
        else
          match expPos64Checked zO0, expHiChecked (DInterval.mulNat z ulI),
                expHiChecked (DInterval.mulNat z uhI) with
          | some ez0, some fl, some fh =>
            let one := DInterval.ofNat 1
            let r0 := (DInterval.mul (DInterval.divPos hiI den0)
              (DInterval.sub (DInterval.sub ez0 one) zO0)).hi
            if a1.posGuard then
              let den1 := DInterval.mul (DInterval.mulNat 5 plLo) (DInterval.sq a1)
              if !den1.posGuard then none
              else
                match expPos64Checked za1 with
                | none => none
                | some ez1 =>
                  let r1 := (DInterval.mul (DInterval.divPos hiI den1)
                    (DInterval.sub (DInterval.sub ez1 one) za1)).hi
                  some (⟨z, r0, r1, fl, fh⟩ :: rest)
            else
              some (⟨z, r0, SInt.zero, fl, fh⟩ :: rest)
          | _, _, _ => none

def evalIncMgfCands (j k : Nat) (alI ahI : DInterval) (curRight : SInt) (curVal curLip : SInt) :
    List IncMgfProd → Option (SInt × SInt × SInt)
  | [] => some (curRight, curVal, curLip)
  | pr :: prs =>
    let mgfHi := maxMgfHiDI j pr.r0 pr.r1 alI ahI
    match expNeg64Checked (DInterval.ofNat (Nat.mul pr.z (Nat.sub j k))) with
    | none => none
    | some eNeg =>
      let cHi := (DInterval.mul ⟨mgfHi, mgfHi⟩ ⟨eNeg.hi, eNeg.hi⟩).hi
      let cPt : DInterval := ⟨cHi, cHi⟩
      let rCand := (DInterval.mul cPt ⟨pr.fh, pr.fh⟩).hi
      let lVal := (DInterval.mul cPt ⟨pr.fl, pr.fl⟩).hi
      let lLip := (DInterval.mul (DInterval.mulNat pr.z cPt) ⟨pr.fh, pr.fh⟩).hi
      let nextRight := SInt.min curRight rCand
      if SInt.blt lVal curVal then
        evalIncMgfCands j k alI ahI nextRight lVal lLip prs
      else
        evalIncMgfCands j k alI ahI nextRight curVal curLip prs

def incomingLoopDI (k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (prods : List IncMgfProd) : Nat → Nat → Option (SInt × SInt × SInt)
  | 0, _ => some (SInt.zero, SInt.zero, SInt.zero)
  | rem + 1, j =>
    let direct := DInterval.add (DInterval.mulNat (Nat.sub 5 j) s0I) (DInterval.mulNat j s1I)
    let one := DInterval.ofNat 1
    let coupled := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat j) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI))
          nV))
    let vS := SInt.min direct.hi coupled.hi
    let dl := DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI
    let dh := DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI
    if SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard then
      let vPt : DInterval := ⟨vS, vS⟩
      let dl2 := DInterval.sq dl
      let dh2 := DInterval.sq dh
      let denR := DInterval.add vPt dl2
      let denL := DInterval.add vPt dh2
      if denR.posGuard && denL.posGuard then
        let r0Cand := (DInterval.divPos vPt denR).hi
        let l0Val := (DInterval.divPos vPt denL).hi
        let lipOpt : Option SInt :=
          if Nat.beq vS.mag 0 then some SInt.zero
          else if SInt.ble vS (DInterval.mulNat 3 dl2).lo then
            let sqR := DInterval.sq denR
            if sqR.posGuard then
              some (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dl) sqR).hi
            else none
          else if SInt.ble (DInterval.mulNat 3 dh2).hi vS then
            let sqL := DInterval.sq denL
            if sqL.posGuard then
              some (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dh) sqL).hi
            else none
          else
            match DInterval.sqrtChecked (DInterval.mulNat 3 vPt) with
            | none => none
            | some sr3V =>
              if sr3V.posGuard then
                some (DInterval.divPos (DInterval.ofURat ⟨9, 8⟩) sr3V).hi
              else none
        match lipOpt with
        | none => none
        | some lip0 =>
          match evalIncMgfCands j k alI ahI r0Cand l0Val lip0 prods,
                incomingLoopDI k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods rem (Nat.add j 1) with
          | some (bestR, bestL, bestLip), some (accR, accL, accLip) =>
            let (_, bjHi) := binom5MassBoundsDI pl pu j
            let mjPt : DInterval := ⟨bjHi, bjHi⟩
            some (SInt.add (DInterval.mul mjPt ⟨bestR, bestR⟩).hi accR,
                  SInt.add (DInterval.mul mjPt ⟨bestL, bestL⟩).hi accL,
                  SInt.add (DInterval.mul mjPt ⟨bestLip, bestLip⟩).hi accLip)
          | _, _ => none
      else none
    else none

/-- Returns `(incTotal, incLeft, incLip, gaussLip)` for incoming counts `j = k + 1 .. 5`. -/
def incomingPerCount5DI (k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    Option (SInt × SInt × SInt × SInt) :=
  let one := DInterval.ofNat 1
  let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  let plLo : DInterval := ⟨plI.lo, plI.lo⟩
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo then
    match buildIncProductsDI hiI qLo plLo o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => none
    | some prods =>
      match incomingLoopDI k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods
              (Nat.sub 5 k) (Nat.add k 1) with
      | none => none
      | some (incR, incL, incLip) =>
        let t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
        let t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat 5 plI)
        let tHi := SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                            (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))
        let expDen := DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)
        if !expDen.posGuard then none
        else
          let expArg := DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen
          if SInt.blt expArg.hi (DInterval.ofNat 10).lo then
            match DInterval.sqrtChecked (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩),
                  expNeg64Checked expArg with
            | some srDen, some eNeg =>
              if srDen.posGuard then
                let gaussLip := (DInterval.divPos (DInterval.mul phi0DI eNeg) srDen).lo
                let incTot := if SInt.ble incLip gaussLip then SInt.min incR incL else incR
                some (incTot, incL, incLip, gaussLip)
              else none
            | _, _ => none
          else
            some (incR, incL, incLip, SInt.zero)
  else none

/-- Evaluates one endpoint `λ₀` of `centeredBinomGauss5DI`. -/
def centeredBinomGaussEndDI (k : Nat)
    (pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd : DInterval) : Option SInt :=
  let denLo := (DInterval.add nVl lamEnd).lo
  let denHi := (DInterval.add nVh lamEnd).hi
  if SInt.ble denLo denHi then
    let denC : DInterval := ⟨denLo, denHi⟩
    if denC.posGuard then
      match DInterval.sqrtChecked denC with
      | none => none
      | some srC =>
        if srC.posGuard then
          let numC := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 pI)
          let twoDen := DInterval.mulNat 2 denC
          let twoDenSr := DInterval.mul twoDen srC
          if twoDen.posGuard && twoDenSr.posGuard then
            match expNeg64Checked (DInterval.divPos (DInterval.sq numC) twoDen) with
            | none => none
            | some ePhi =>
              let phiC := DInterval.mul phi0DI ePhi
              let one := DInterval.ofNat 1
              let termInner := DInterval.add
                (DInterval.divPos (DInterval.ofNat 5) srC)
                (DInterval.divPos
                  (DInterval.mul (DInterval.mulNat 5 numC) (DInterval.sub one (DInterval.mulNat 2 pI)))
                  twoDenSr)
              let derivC := DInterval.add bd (DInterval.mul phiC termInner)
              let devMag := SInt.max (SInt.absVal derivC.lo) (SInt.absVal derivC.hi)
              let devS := (DInterval.mul ⟨devMag, devMag⟩ wI).hi
              let numMid := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 pmI)
              let denMid := DInterval.add (DInterval.mulNat 5 vmI) lamEnd
              match normalLowerDI numMid denMid with
              | none => none
              | some normMidLo =>
                some (SInt.add (DInterval.sub cdfMid ⟨normMidLo, normMidLo⟩).hi devS)
          else none
        else none
    else none
  else none

/-- Upper bound `SInt` on `signBinomCDF 5 k p - Φ((k + ul - 5 p) / √(5 p (1 - p) + λ))`
over `p ∈ [pl, pu]` and `λ ∈ [lo, hi]`. -/
def centeredBinomGauss5DI (k : Nat) (pl pu : URat)
    (plI puI pI loI hiI ulI nVl nVh : DInterval) : Option SInt :=
  let pmI := DInterval.divNat (DInterval.add plI puI) 2
  let wI := DInterval.divNat (DInterval.sub puI plI) 2
  let one := DInterval.ofNat 1
  let oneSubP := DInterval.sub one pI
  if oneSubP.posGuard then
    let cdfMid := binom5CdfMidAux pmI (Nat.add k 1)
    let (bkLo, bkHi) := binom5MassBoundsDI pl pu k
    let bd := DInterval.neg
      (DInterval.divPos (DInterval.mulNat (Nat.sub 5 k) ⟨bkLo, bkHi⟩) oneSubP)
    let vmI := DInterval.mul pmI (DInterval.sub one pmI)
    match centeredBinomGaussEndDI k pI pmI wI vmI cdfMid bd ulI nVl nVh loI,
          centeredBinomGaussEndDI k pI pmI wI vmI cdfMid bd ulI nVl nVh hiI with
    | some ansLo, some ansHi => some (SInt.max ansLo ansHi)
    | _, _ => none
  else none

/-! ## 5. Farkas Dual Linear & Emptiness Checkers and Leaf / Tree Verifiers -/

/-- Accumulates `∑_r (w_r / 10^6) * (c_r, a_r, b_r)` across halfplanes `a_r m0 + b_r m1 ≤ c_r`. -/
def dualAccumDI :
    List (DInterval × DInterval × DInterval) → List Nat → DInterval × DInterval × DInterval
  | [], _ => (DInterval.zero, DInterval.zero, DInterval.zero)
  | _, [] => (DInterval.zero, DInterval.zero, DInterval.zero)
  | (pa, pb, pc) :: ps, wn :: wns =>
    let (accC, accA, accB) := dualAccumDI ps wns
    if Nat.beq wn 0 then (accC, accA, accB)
    else
      let wI := DInterval.ofURat ⟨wn, 1000000⟩
      (DInterval.add (DInterval.mul wI pc) accC,
       DInterval.add (DInterval.mul wI pa) accA,
       DInterval.add (DInterval.mul wI pb) accB)

/-- Certifies emptiness of `{ (m0, m1) ∈ m0Box × m1Box | ∀ r, a_r m0 + b_r m1 ≤ c_r }`. -/
def checkDualEmptyDI (m0Box m1Box : DInterval)
    (planes : List (DInterval × DInterval × DInterval)) (ws : List Nat) : Bool :=
  let (accC, accA, accB) := dualAccumDI planes ws
  let tot := DInterval.add
    (DInterval.add accC (DInterval.mul (DInterval.neg accA) m0Box))
    (DInterval.mul (DInterval.neg accB) m1Box)
  SInt.blt tot.hi SInt.zero

/-- Returns a sound `SInt` upper bound on `B + cx * m0 + cy * m1` over `m0Box × m1Box`
subject to `planes` using dual weights `ws` (`den = 10^6`). -/
def evalDualLinearHiDI (m0Box m1Box : DInterval)
    (planes : List (DInterval × DInterval × DInterval))
    (bS : SInt) (cx cy : DInterval) (ws : List Nat) : SInt :=
  let (accC, accA, accB) := dualAccumDI planes ws
  let tot := DInterval.add
    (DInterval.add ⟨bS, bS⟩ accC)
    (DInterval.add
      (DInterval.mul (DInterval.sub cx accA) m0Box)
      (DInterval.mul (DInterval.sub cy accB) m1Box))
  tot.hi

/-- Five dual weight lists for Bernstein control points `i = 0..4`. -/
structure DualWeights5 where
  w0 : List Nat
  w1 : List Nat
  w2 : List Nat
  w3 : List Nat
  w4 : List Nat
deriving Repr, DecidableEq

def DualWeights5.get (dw : DualWeights5) : Nat → List Nat
  | 0 => dw.w0
  | 1 => dw.w1
  | 2 => dw.w2
  | 3 => dw.w3
  | _ => dw.w4

/-- Certificate for one piece of the denominator-switched `normalized` polytope. -/
inductive NormPieceCert where
  | empty (ws : List Nat)
  | active (dw : DualWeights5)
deriving Repr, DecidableEq

/-- Closing mode witness for a leaf of `n5.count-002`. -/
inductive LeafMode where
  | emptyMean
  | emptyPhase
  | emptyRho
  | fast
  | coupled (aa20 : Nat) (dw : DualWeights5)
  | normalized (aa20 : Nat) (p1 p2 : NormPieceCert)
deriving Repr, DecidableEq

/-- Complete leaf witness: `≤ 4` `boxSharpLowerDI` cuts plus closing mode. -/
structure LeafCert where
  sharpCuts : List (Bool × SInt)
  mode : LeafMode
deriving Repr, DecidableEq

/-- 5-dimensional count-forest box `[pL, pU] × [lamL, lamU] × [alL, alU] × [uL, uU] × [a0L, a0U]`. -/
structure Box5 where
  pL : URat
  pU : URat
  lamL : URat
  lamU : URat
  alL : URat
  alU : URat
  uL : SRat
  uU : SRat
  a0L : URat
  a0U : URat
deriving Repr, DecidableEq

def Box5.valid (b : Box5) : Bool :=
  b.pL.pos && b.pU.valid && URat.leVal b.pL b.pU && URat.leVal b.pU ⟨2, 5⟩ &&
  b.lamL.valid && b.lamU.valid && URat.leVal b.lamL b.lamU &&
  b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩ &&
  b.uL.valid && b.uU.valid && SRat.leVal ⟨true, 1, 2⟩ b.uL &&
    SRat.leVal b.uL b.uU && SRat.leVal b.uU ⟨false, 1, 2⟩ &&
  b.a0L.valid && b.a0U.valid && URat.leVal b.a0L b.a0U

def Box5.eqVal (a b : Box5) : Bool :=
  URat.eqVal a.pL b.pL && URat.eqVal a.pU b.pU &&
  URat.eqVal a.lamL b.lamL && URat.eqVal a.lamU b.lamU &&
  URat.eqVal a.alL b.alL && URat.eqVal a.alU b.alU &&
  SRat.eqVal a.uL b.uL && SRat.eqVal a.uU b.uU &&
  URat.eqVal a.a0L b.a0L && URat.eqVal a.a0U b.a0U

/-- Root box of `n5.count-002` (`panel039`). -/
def panel039RootBox : Box5 :=
  { pL := ⟨39, 100⟩
  , pU := ⟨2, 5⟩
  , lamL := ⟨0, 1⟩
  , lamU := ⟨159747, 125000⟩
  , alL := ⟨0, 1⟩
  , alU := ⟨1, 1⟩
  , uL := ⟨true, 1, 2⟩
  , uU := ⟨false, 1, 2⟩
  , a0L := ⟨0, 1⟩
  , a0U := ⟨654329, 500000⟩ }

/-- Binary subdivision tree on `Box5` with archived leaf boxes and leaf witnesses. -/
inductive CountTree where
  | split (axis : Nat) (cut : SRat) (left right : CountTree)
  | leaf (box : Box5) (cert : LeafCert)
deriving Repr, DecidableEq

/-- Outward enclosure of `3 * aa^2 * V - 3 * V^2` across `V ∈ [vInt.lo, vInt.hi]`. -/
def concave4DI (vInt aa : DInterval) : DInterval :=
  let aa2Mul3 := DInterval.mulNat 3 (DInterval.sq aa)
  let aa2Half := DInterval.divNat (DInterval.sq aa) 2
  let vlPt : DInterval := ⟨vInt.lo, vInt.lo⟩
  let vhPt : DInterval := ⟨vInt.hi, vInt.hi⟩
  let evalAt (vPt : DInterval) : DInterval :=
    DInterval.sub (DInterval.mul aa2Mul3 vPt) (DInterval.mulNat 3 (DInterval.sq vPt))
  let loV := SInt.min (evalAt vlPt).lo (evalAt vhPt).lo
  let hiV :=
    if SInt.ble vInt.hi aa2Half.lo then (evalAt vhPt).hi
    else if SInt.ble aa2Half.hi vInt.lo then (evalAt vlPt).hi
    else (DInterval.divNat (DInterval.mulNat 3 (DInterval.pow aa 4)) 4).hi
  ⟨loV, hiV⟩

/-- Evaluates the 5 coupled Bernstein upper bounds across `i = 0..4`. -/
def evalCoupledBernstein5Hi (k : Nat) (m0Box m1Box : DInterval)
    (planes : List (DInterval × DInterval × DInterval))
    (baseB : Coeffs5SInt) (ulI uhI massLo a0Pt o0 a1 o1Pt denomQ : DInterval)
    (dw : DualWeights5) : SInt :=
  let stepI (i : Nat) : SInt :=
    let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i (DInterval.sub uhI ulI)) 4)
    let cxI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
        (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
    let cyI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat k massLo)
        (DInterval.sub (DInterval.sub o1Pt a1) (DInterval.mulNat 4 phI))) denomQ
    evalDualLinearHiDI m0Box m1Box planes (baseB.get i) cxI cyI (dw.get i)
  SInt.max (SInt.max (SInt.max (SInt.max (stepI 0) (stepI 1)) (stepI 2)) (stepI 3)) (stepI 4)

/-- Checks all 5 Bernstein indices on one active `normalized` piece (`≤ 0`). -/
def checkNormPiece5 (k : Nat) (isPiece2 : Bool) (m0Box m1Box : DInterval)
    (planesP : List (DInterval × DInterval × DInterval))
    (baseB : Coeffs5SInt) (ulI uhI massLo a0Pt o0 a1 o1Pt denomQ : DInterval)
    (sq5Hi capDI : DInterval) (rhoLoS offsetLoS : SInt) (cDen cxRho cyRho : DInterval)
    (dw : DualWeights5) : Bool :=
  let checkI (i : Nat) : Bool :=
    let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i (DInterval.sub uhI ulI)) 4)
    let cxI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
        (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
    let cyI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat k massLo)
        (DInterval.sub (DInterval.sub o1Pt a1) (DInterval.mulNat 4 phI))) denomQ
    let basePt : DInterval := ⟨baseB.get i, baseB.get i⟩
    if !isPiece2 then
      let b1 := (DInterval.sub (DInterval.mul sq5Hi basePt)
        (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi
      let ub := evalDualLinearHiDI m0Box m1Box planesP b1
        (DInterval.mul sq5Hi cxI) (DInterval.mul sq5Hi cyI) (dw.get i)
      SInt.ble ub SInt.zero
    else
      let b2 := (DInterval.sub (DInterval.mul sq5Hi basePt)
        (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi
      let ub := evalDualLinearHiDI m0Box m1Box planesP b2
        (DInterval.sub (DInterval.mul sq5Hi cxI) (DInterval.mul cDen cxRho))
        (DInterval.sub (DInterval.mul sq5Hi cyI) (DInterval.mul cDen cyRho)) (dw.get i)
      SInt.ble ub SInt.zero
  checkI 0 && checkI 1 && checkI 2 && checkI 3 && checkI 4

/-- Builds the linear halfspace constraints `(planes, offsetLoS)` on `(m0, m1)` from the
third-moment strip and optional Hankel/defect cut. -/
def buildLeafPlanesDI
    (plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt : DInterval)
    (a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS : SInt) :
    List (DInterval × DInterval × DInterval) × SInt :=
  let one := DInterval.ofNat 1
  let ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  let a0Pt : DInterval := ⟨a0S, a0S⟩
  let a1Pt : DInterval := ⟨a1S, a1S⟩
  let qC0u :=
    if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
    else DInterval.sub one ⟨plI.lo, plI.lo⟩
  let pC1u : DInterval :=
    if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
  let rawHi := DInterval.add
    (DInterval.add
      (DInterval.add
        (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
        (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
      (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
    (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
  let rawHiPos := SInt.maxZero rawHi.hi
  let rhohS := SInt.min
    (DInterval.ofURat ⟨11, 10⟩).hi
    (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi
  let pmI := DInterval.divNat (DInterval.add plI puI) 2
  let wI := DInterval.divNat (DInterval.sub puI plI) 2
  let tlS := (DInterval.sub
    (DInterval.sub
      (DInterval.mul rhoLoPt h3LoPt)
      (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi))))
    (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).lo
  let thS := (DInterval.sub
    (DInterval.sub
      (DInterval.mul ⟨rhohS, rhohS⟩ h3HiPt)
      (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo))))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))).hi
  let maxSumMag := SInt.max (SInt.absVal (SInt.add xlS ylS)) (SInt.absVal (SInt.add xhS yhS))
  let errRhoS := (DInterval.mul wI ⟨maxSumMag, maxSumMag⟩).hi
  let stripLoS := SInt.sub tlS errRhoS
  let stripHiS := SInt.add thS errRhoS
  let cxRho := DInterval.neg (DInterval.sub one pmI)
  let cyRho := pmI
  let basePlanes : List (DInterval × DInterval × DInterval) :=
    [ (cxRho, cyRho, ⟨stripHiS, stripHiS⟩)
    , (DInterval.neg cxRho, DInterval.neg cyRho, ⟨SInt.negate stripLoS, SInt.negate stripLoS⟩) ]
  let l0D := SInt.max a0lS (DInterval.divPos ⟨s0.lo, s0.lo⟩ o0).lo
  let l1D := (DInterval.divPos ⟨s1.lo, s1.lo⟩ o1).lo
  let plLo : DInterval := ⟨plI.lo, plI.lo⟩
  let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  let c0D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ssLo (DInterval.ofNat 3)))
    (DInterval.mulNat 6 a0Pt)
  let c1D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ssLo one))
    (DInterval.mulNat 6 a1Pt)
  let planes : List (DInterval × DInterval × DInterval) :=
    match inwardMinDI l0D a0S l1D a1S dS with
    | some inwMin =>
      if SInt.ble SInt.zero inwMin && SInt.ble SInt.zero c0D.lo && SInt.ble SInt.zero c1D.lo then
        let coBin : Coeffs5DI :=
          ⟨DInterval.zero,
           DInterval.sub ssLo one,
           DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
           DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
           DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
        let (binLoRaw, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
        let binLo := SInt.maxZero binLoRaw
        let baseDef := DInterval.add
          (DInterval.add
            (DInterval.add ⟨binLo, binLo⟩ (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
            (DInterval.mul (DInterval.mul qLo ⟨s0.lo, s0.lo⟩) c0D))
          (DInterval.mul (DInterval.mul plLo ⟨s1.lo, s1.lo⟩) c1D)
        let axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
        let byD := DInterval.mul (DInterval.sub ssLo one) pmI
        let maxM0 := SInt.max (SInt.absVal xlS) (SInt.absVal xhS)
        let maxM1 := SInt.max (SInt.absVal ylS) (SInt.absVal yhS)
        let errD := DInterval.add
          (DInterval.mul (DInterval.mul (DInterval.add ssLo one) wI) ⟨maxM0, maxM0⟩)
          (DInterval.mul (DInterval.mul (DInterval.sub ssLo one) wI) ⟨maxM1, maxM1⟩)
        let upperD := DInterval.add
          (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ h3HiPt) ⟨baseDef.lo, baseDef.lo⟩)
          ⟨errD.hi, errD.hi⟩
        basePlanes ++ [(axD, byD, ⟨upperD.hi, upperD.hi⟩)]
      else basePlanes
    | none => basePlanes
  let baseNorm := DInterval.add
    (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))
  let offsetLoS := SInt.sub baseNorm.lo errRhoS
  (planes, offsetLoS)

/-- Builds the degree-4 Bernstein upper control vector `baseB` for the outgoing-quartic scalar part. -/
def buildLeafQuarticBaseBDI (k : Nat)
    (ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt : DInterval)
    (bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS : SInt) : Coeffs5SInt :=
  let one := DInterval.ofNat 1
  let driftS := SInt.sub incLipS gaussLipS
  let driftI : DInterval := ⟨driftS, driftS⟩
  let baseIntS := SInt.add (SInt.min (SInt.sub cumBkHi normLoS) centHiS) incLeftS
  let interI := DInterval.sub ⟨baseIntS, baseIntS⟩ (DInterval.mul driftI ulI)
  let massLo : DInterval := ⟨bkLo, bkLo⟩
  let j4 := DInterval.add
    (DInterval.mulNat (Nat.sub 5 k) (DInterval.sq s0))
    (DInterval.mulNat k (DInterval.sq s1))
  let suppCost := DInterval.add
    (DInterval.mulNat (Nat.sub 5 k) (DInterval.mul (DInterval.mul o0 a0Pt) s0))
    (DInterval.mulNat k (DInterval.mul (DInterval.mul a1Pt o1) s1))
  let conc := concave4DI vInt aa
  let negMass := DInterval.neg massLo
  let sc0 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass
        (DInterval.sub (DInterval.add conc (DInterval.mulNat 3 j4)) suppCost)) denomQ) interI
  let sc1 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass
        (DInterval.neg (DInterval.mulNat 2 (DInterval.pow aa 3)))) denomQ) driftI
  let sc2 := DInterval.divPos
    (DInterval.mul negMass
      (DInterval.sub (DInterval.mulNat 3 (DInterval.sq aa)) (DInterval.mulNat 6 vInt))) denomQ
  let sc4 := DInterval.divPos (DInterval.mul negMass (DInterval.neg one)) denomQ
  (bernstein4BoundsDI ⟨sc0, sc1, sc2, DInterval.zero, sc4⟩ ulI uhI).2

/-- Stage 4 mode dispatch (`.fast`, `.coupled`, `.normalized`). -/
def checkLeafStage4ModeDI (scoreCap : URat) (k : Nat) (mode : LeafMode)
    (plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
     bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  if !rhoLoPt.posGuard then false
  else
    let multHiS := (DInterval.divPos ⟨sqrt5DI.hi, sqrt5DI.hi⟩ rhoLoPt).hi
    let capDI := DInterval.ofURat scoreCap
    let a0Pt : DInterval := ⟨a0S, a0S⟩
    let a1Pt : DInterval := ⟨a1S, a1S⟩
    let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
    let massLo : DInterval := ⟨bkLo, bkLo⟩
    match mode with
    | .fast =>
      let ownLossLo :=
        (DInterval.mul massLo ⟨SInt.sub one.lo cheapS, SInt.sub one.lo cheapS⟩).lo
      let d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
      let d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
      let diffFast := SInt.maxZero (SInt.min d1 d2)
      let fastScore := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨diffFast, diffFast⟩).hi
      SInt.ble fastScore capDI.lo
    | .coupled aa20 dw =>
      if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
      else
        let aa := DInterval.ofURat ⟨aa20, 20⟩
        let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        if !denomQ.posGuard then false
        else
          match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S,
                cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                DInterval.sqrtChecked (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
          | some xlS, some xhS, some ylS, some yhS, some c0uS, some c1uS, some h3LoD =>
            let h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
            if !(SInt.ble xlS xhS && SInt.ble ylS yhS && h3LoPt.posGuard) then false
            else
              let m0Box : DInterval := ⟨xlS, xhS⟩
              let m1Box : DInterval := ⟨ylS, yhS⟩
              let (planes, _) := buildLeafPlanesDI plI puI vlLo vhHi s0 s1 o0 o1
                h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
              let baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
              let maxCoupled := evalCoupledBernstein5Hi k m0Box m1Box
                planes baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ dw
              let maxPos := SInt.maxZero maxCoupled
              let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
              SInt.ble scS capDI.lo
          | _, _, _, _, _, _, _ => false
    | .normalized aa20 p1 p2 =>
      if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
      else
        let aa := DInterval.ofURat ⟨aa20, 20⟩
        let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        if !denomQ.posGuard then false
        else
          match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S,
                cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                DInterval.sqrtChecked (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
          | some xlS, some xhS, some ylS, some yhS, some c0uS, some c1uS, some h3LoD =>
            let h3LoPt : DInterval := ⟨h3LoD.lo, h3LoD.lo⟩
            if !(SInt.ble xlS xhS && SInt.ble ylS yhS && h3LoPt.posGuard) then false
            else
              let m0Box : DInterval := ⟨xlS, xhS⟩
              let m1Box : DInterval := ⟨ylS, yhS⟩
              let (planes, offsetLoS) := buildLeafPlanesDI plI puI vlLo vhHi s0 s1 o0 o1
                h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
              let baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
              let pmI := DInterval.divNat (DInterval.add plI puI) 2
              let cxRho := DInterval.neg (DInterval.sub one pmI)
              let cyRho := pmI
              let swI := DInterval.sub (DInterval.mul h3HiPt rhoLoPt) ⟨offsetLoS, offsetLoS⟩
              let planesP1 := planes ++ [(cxRho, cyRho, ⟨swI.hi, swI.hi⟩)]
              let planesP2 := planes ++ [(DInterval.neg cxRho, DInterval.neg cyRho,
                ⟨SInt.negate swI.lo, SInt.negate swI.lo⟩)]
              let invH3 := DInterval.invPos h3HiPt
              let cDen := DInterval.mul ⟨capDI.lo, capDI.lo⟩ ⟨invH3.lo, invH3.lo⟩
              let sq5Hi : DInterval := ⟨sqrt5DI.hi, sqrt5DI.hi⟩
              let ok1 := match p1 with
                | .empty ws => checkDualEmptyDI m0Box m1Box planesP1 ws
                | .active dw =>
                  checkNormPiece5 k false m0Box m1Box planesP1
                    baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                    sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
              let ok2 := match p2 with
                | .empty ws => checkDualEmptyDI m0Box m1Box planesP2 ws
                | .active dw =>
                  checkNormPiece5 k true m0Box m1Box planesP2
                    baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                    sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
              ok1 && ok2
          | _, _, _, _, _, _, _ => false
    | _ => false

/-- Stage 4 envelope computation (`vInt`, `cheapOpt`, `incomingPerCount5DI`, `normalLowerDI`,
`centeredBinomGauss5DI`) feeding `checkLeafStage4ModeDI`. -/
def checkLeafStage4DI (scoreCap : URat) (k : Nat) (b : Box5) (mode : LeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let a1Pt : DInterval := ⟨a1S, a1S⟩
  let (bkLo, _) := binom5MassBoundsDI b.pL b.pU k
  let cumBkHi := binom5CumHiAux plI (Nat.add k 1)
  let nVl := DInterval.mulNat 5 vlLo
  let nVh := DInterval.mulNat 5 vhHi
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if !nV.posGuard then false
  else
    let vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul
            (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI)) nV))
    let vLo0 := SInt.maxZero vRaw.lo
    let vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
    let vIntLo := SInt.max vLo0 vSum.lo
    let vIntHi := SInt.min vRaw.hi vSum.hi
    if !(SInt.ble vIntLo vIntHi && SInt.ble SInt.zero vIntLo) then false
    else
      let vInt : DInterval := ⟨vIntLo, vIntHi⟩
      let cheapOpt : Option SInt :=
        if SInt.blt uhI.hi SInt.zero then
          let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
          let uhSq := DInterval.sq ⟨uhI.hi, uhI.hi⟩
          let denCh := DInterval.add vMaxPt uhSq
          if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
        else some one.lo
      let numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
      let denNormLo := (DInterval.add nVl loI).lo
      let denNormHi := (DInterval.add nVh hiI).hi
      if !SInt.ble denNormLo denNormHi then false
      else
        let denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨denNormLo, denNormHi⟩
        match cheapOpt,
              incomingPerCount5DI k b.pL b.pU plI puI pI loI hiI lamI
                alI ahI alphaI ulI uhI s0 s1 o0 a1Pt nVl nVh,
              normalLowerDI numNorm denNorm,
              centeredBinomGauss5DI k b.pL b.pU plI puI pI loI hiI ulI nVl nVh with
        | some cheapS, some (incS, incLeftS, incLipS, gaussLipS),
          some normLoS, some centHiS =>
          checkLeafStage4ModeDI scoreCap k mode plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
            a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
            bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
        | _, _, _, _ => false

/-- Stage 2 sharp support/variance cuts and Stage 3 third-moment lower bound (`rhoLoS`). -/
def checkLeafStage3DI (scoreCap : URat) (k : Nat) (b : Box5) (cert : LeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let o0S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat ⟨17, 10⟩) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi
  let o1S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat ⟨11, 5⟩) ⟨srHi, srHi⟩)
    (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  let o0 : DInterval := ⟨o0S, o0S⟩
  let o1 : DInterval := ⟨o1S, o1S⟩
  let ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  let ssSub1 := DInterval.sub ssLo one
  let oneSubP := DInterval.sub one pI
  let muI := DInterval.ofURat ⟨61663, 125000⟩
  let mu3 := DInterval.mulNat 3 muI
  if !(o0.posGuard && o1.posGuard && ssSub1.posGuard &&
       pI.posGuard && oneSubP.posGuard && mu3.posGuard) then false
  else
    let ghI := DInterval.ofURat ⟨523583, 1000000⟩
    let priceLo := SInt.sub (SInt.max ssSub1.lo (DInterval.sub ssLo ghI).lo) dCapS
    let sq1 := (DInterval.sub (DInterval.ofNat 2)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo
    let sq2 :=
      if SInt.blt SInt.zero priceLo then
        (DInterval.divPos (DInterval.mulNat 2 ⟨priceLo, priceLo⟩) mu3).lo
      else SInt.zero
    let sqLo := SInt.max SInt.zero (SInt.max sq1 sq2)
    match DInterval.sqrtChecked ⟨sqLo, sqLo⟩ with
    | none => false
    | some gapD =>
      let gapLo := gapD.lo
      let dS := (DInterval.sub one (DInterval.mul ⟨gapLo, gapLo⟩ ⟨srLo, srLo⟩)).hi
      let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
      let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
      let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
        (DInterval.mul (DInterval.ofURat ⟨140613, 1000000⟩) ⟨srLo, srLo⟩)).hi
      let sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
        (DInterval.mul (DInterval.ofURat ⟨105981, 500000⟩) ⟨srLo, srLo⟩)).hi
      let a0lS := SInt.max (DInterval.ofURat b.a0L).lo
        (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
      let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
      let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
      let a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
      if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then false
      else
        let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
        let s1Hi1 := SInt.min s1Init.hi
          (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
        if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then false
        else
          let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
          let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
          match applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                  a0lS l1S dS dCapS a0hS a1InitS cert.sharpCuts with
          | none => false
          | some (a0S, a1S) =>
            let a0Pt : DInterval := ⟨a0S, a0S⟩
            let a1Pt : DInterval := ⟨a1S, a1S⟩
            let s0Hi2 := SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi
            let s1Hi2 := SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi
            if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2 &&
                 SInt.ble SInt.zero s0Mid.lo && SInt.ble SInt.zero s1Mid.lo) then false
            else
              let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
              let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
              let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
              let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
              match boundedCubicLoDI s0 a0S, boundedCubicLoDI s1 a1S,
                    DInterval.sqrtChecked (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3) with
              | some c0S, some c1S, some h3HiD =>
                let h3Hi := h3HiD.hi
                let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
                if !(h3HiPt.posGuard && vlLo.posGuard) then false
                else
                  let qC0 :=
                    if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
                    else DInterval.sub one ⟨puI.hi, puI.hi⟩
                  let pC1 : DInterval :=
                    if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩ else ⟨plI.lo, plI.lo⟩
                  let rawRho := DInterval.add
                    (DInterval.add
                      (DInterval.add
                        (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                        (DInterval.mul (DInterval.mulNat 3 vlLo)
                          (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
                      (DInterval.mul qC0 ⟨c0S, c0S⟩))
                    (DInterval.mul pC1 ⟨c1S, c1S⟩)
                  let rawRhoPos := SInt.maxZero rawRho.lo
                  let rhoLoS := SInt.max one.lo
                    (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo
                  match cert.mode with
                  | .emptyRho => SInt.blt (DInterval.ofURat ⟨11, 10⟩).hi rhoLoS
                  | _ =>
                    checkLeafStage4DI scoreCap k b cert.mode
                      plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
                      a0lS a0S a1S o0S o1S dS dCapS h3Hi rhoLoS
              | _, _, _ => false

/-- Verifies a single leaf `b` of count `k ≤ 5` against `scoreCap`. -/
def checkPanel039LeafDI (scoreCap : URat) (k : Nat) (b : Box5) (cert : LeafCert) : Bool :=
  if !(scoreCap.pos && Nat.ble k 5 && b.valid) then false
  else if URat.ltVal ⟨188969, 1000000⟩ b.lamL then true
  else
    let hiU : URat := if URat.leVal b.lamU ⟨188969, 1000000⟩ then b.lamU else ⟨188969, 1000000⟩
    let one := DInterval.ofNat 1
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let pI := DInterval.hullURat b.pL b.pU
    let vlI := DInterval.mul plI (DInterval.sub one plI)
    let vhI := DInterval.mul puI (DInterval.sub one puI)
    let loI := DInterval.ofURat b.lamL
    let hiI := DInterval.ofURat hiU
    let lamI := DInterval.hullURat b.lamL hiU
    let sI := DInterval.divNat lamI 5
    let alI := DInterval.ofURat b.alL
    let ahI := DInterval.ofURat b.alU
    let alphaI := DInterval.hullURat b.alL b.alU
    let ulI := DInterval.ofSRat b.uL
    let uhI := DInterval.ofSRat b.uU
    match cert.mode with
    | .emptyMean =>
      match DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩),
            DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
      | some denMh, some denMl =>
        if denMh.posGuard && denMl.posGuard then
          let mhS := (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi
          let mlS := (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo
          SInt.blt mhS (DInterval.ofURat ⟨91071, 200000⟩).lo ||
          SInt.blt (DInterval.ofURat ⟨61663, 125000⟩).hi mlS
        else false
      | _, _ => false
    | _ =>
      match DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩),
            DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
      | some srLoD, some srHiD =>
        let srLo := srLoD.lo
        let srHi := srHiD.hi
        if !SInt.ble ulI.lo uhI.hi then false
        else
          let sr : DInterval := ⟨srLo, srHi⟩
          if !sr.posGuard then false
          else
            let hRaw := DInterval.divPos
              (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                (DInterval.mulNat 5 pI)) sr
            let hMaxHi := (DInterval.ofURat ⟨354927, 200000⟩).hi
            let hlS := SInt.max hRaw.lo (SInt.negate hMaxHi)
            let hhS := SInt.min hRaw.hi hMaxHi
            match cert.mode with
            | .emptyPhase => SInt.blt hhS hlS
            | _ =>
              if !SInt.ble hlS hhS then false
              else
                let hI : DInterval := ⟨hlS, hhS⟩
                match quadraticCapPanel039DI hI with
                | none => false
                | some dCapS =>
                  checkLeafStage3DI scoreCap k b cert
                    plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI
                    srLo srHi dCapS
      | _, _ => false

/-- Subdivides `curBox` along `axis ∈ {0..4}` at `cut`, verifying interior containment. -/
def splitBox5Checked (curBox : Box5) (axis : Nat) (cut : SRat) : Option (Box5 × Box5) :=
  if !cut.valid then none
  else
    match axis with
    | 0 =>
      if !cut.neg then
        let cU : URat := ⟨cut.num, cut.den⟩
        if URat.ltVal curBox.pL cU && URat.ltVal cU curBox.pU then
          some ({ curBox with pU := cU }, { curBox with pL := cU })
        else none
      else none
    | 1 =>
      if !cut.neg then
        let cU : URat := ⟨cut.num, cut.den⟩
        if URat.ltVal curBox.lamL cU && URat.ltVal cU curBox.lamU then
          some ({ curBox with lamU := cU }, { curBox with lamL := cU })
        else none
      else none
    | 2 =>
      if !cut.neg then
        let cU : URat := ⟨cut.num, cut.den⟩
        if URat.ltVal curBox.alL cU && URat.ltVal cU curBox.alU then
          some ({ curBox with alU := cU }, { curBox with alL := cU })
        else none
      else none
    | 3 =>
      if SRat.ltVal curBox.uL cut && SRat.ltVal cut curBox.uU then
        some ({ curBox with uU := cut }, { curBox with uL := cut })
      else none
    | 4 =>
      if !cut.neg then
        let cU : URat := ⟨cut.num, cut.den⟩
        if URat.ltVal curBox.a0L cU && URat.ltVal cU curBox.a0U then
          some ({ curBox with a0U := cU }, { curBox with a0L := cU })
        else none
      else none
    | _ => none

/-- Recursively verifies a `CountTree` on `curBox` at count `k`. -/
def checkCountTreeAux (scoreCap : URat) (k : Nat) (curBox : Box5) : CountTree → Bool
  | .leaf box cert =>
    Box5.eqVal box curBox &&
    forceCountBool (checkPanel039LeafDI scoreCap k curBox cert) id
  | .split axis cut left right =>
    match splitBox5Checked curBox axis cut with
    | none => false
    | some (lBox, rBox) =>
      forceCountBool (checkCountTreeAux scoreCap k lBox left) fun okL =>
        if okL then checkCountTreeAux scoreCap k rBox right else false

/-- Verifies a complete 6-root `(k = 0..5)` count forest for `n5.count-002` (`panel039`). -/
def checkPanel039Forest (scoreCap : URat) (roots : List (Nat × CountTree)) : Bool :=
  match roots with
  | [(k0, t0), (k1, t1), (k2, t2), (k3, t3), (k4, t4), (k5, t5)] =>
    Nat.beq k0 0 && Nat.beq k1 1 && Nat.beq k2 2 &&
    Nat.beq k3 3 && Nat.beq k4 4 && Nat.beq k5 5 &&
    checkCountTreeAux scoreCap 0 panel039RootBox t0 &&
    checkCountTreeAux scoreCap 1 panel039RootBox t1 &&
    checkCountTreeAux scoreCap 2 panel039RootBox t2 &&
    checkCountTreeAux scoreCap 3 panel039RootBox t3 &&
    checkCountTreeAux scoreCap 4 panel039RootBox t4 &&
    checkCountTreeAux scoreCap 5 panel039RootBox t5
  | _ => false

end BerryEsseen
