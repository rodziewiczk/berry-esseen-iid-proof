module

public import BerryEsseen.Certificates.FiveGeneralCountDefs

/-!
# General-`n` Count-Forest Checker Definitions (`30 ≤ n ≤ 39`, Arbitrary `[pL, pU] ⊆ (0, 99 / 100]`)

Implements a reusable pure `Bool` / `Nat` / `URat` / `SRat` / `SInt` / `DInterval` count-forest
verifier (`checkFiniteCountForest`) parameterized by sample size `n : Nat`, covering all 235
archived count jobs across `30 ≤ n ≤ 39`:

1. **Unbounded nonnegative exponential / Gaussian enclosures (`expNegNonnegChecked`,
   `gaussPDFNonnegChecked`, `gaussCDFNonnegAnyChecked`, `normalLowerAnyDI`)**: extends
   `expNeg64Checked` from `[0, 64]` to all `[0, ∞)` by monotonicity of `Real.exp (-u)`,
   supporting arbitrary incoming Chernoff exponents `z * (j - k)` and large thresholds.
2. **Common-denominator dyadic midpoint box representation (`Box5Shift`, `splitURatMidCommon`,
   `splitBox5ShiftMid`)**: shifts `u ∈ [-1/2, 1/2]` to `uShift = u + 1/2 ∈ [0, 1]` and bisects
   common-denominator `[lo, hi]` intervals without denominator squaring or `Nat.gcd`, keeping
   certificate ASTs compact (`FiniteCountTree.split axis left right`, `FiniteCountTree.leaf cert`).
3. **Signed phase-quadratic defect caps (`FiniteQuadSpec`, `quadraticCapFiniteDI`),
   gated monotone sharp cuts (`sharpGatesPosDI`, `sharpLowerDI`, `applyMonoSharpCutsDI`),
   termwise box cuts (`applySharpCutsDI`), optional `n = 30` `θ` / `β` / allocation contractions,
   and full general-`n` outgoing/incoming/Farkas modes (`.fast`, `.coupledZero`, `.ownSingle`,
   `.emptyJointCubics`, `.coupled`, `.normalized`).**

Complete real soundness is proved in `BerryEsseen.Certificates.FiniteCountCerts`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Unbounded Nonnegative `exp(-u)` and Gaussian PDF / CDF Enclosures -/

/-- Outward `2^60` enclosure of `Real.exp (-u)` for any nonnegative interval `uI` (`0 ≤ uI.lo ≤ uI.hi`),
delegating `[0, 64]` to `expNeg64Checked` and bounding `[uI.lo, ∞)` via `0 ≤ exp(-u) ≤ exp(-min(uI.lo, 64))`. -/
def expNegNonnegChecked (uI : DInterval) : Option DInterval :=
  if !(uI.nonnegGuard && SInt.ble uI.lo uI.hi) then none
  else
    let cap64 := (DInterval.ofNat 64).lo
    if SInt.ble uI.hi cap64 then
      expNeg64Checked uI
    else
      let mLo := SInt.min uI.lo cap64
      match expNeg64Checked ⟨mLo, mLo⟩ with
      | none => none
      | some eHi => some ⟨SInt.zero, eHi.hi⟩

/-- Upper bound `SInt` on `Real.exp x` for `x` enclosed by `xI` (`xI.hi ≤ 64`, arbitrary lower tail). -/
def expHiAnyChecked (xI : DInterval) : Option SInt :=
  let hiPt : DInterval := ⟨xI.hi, xI.hi⟩
  if SInt.ble SInt.zero xI.hi then
    match expPos64Checked hiPt with
    | none => none
    | some e => some e.hi
  else
    let negPt : DInterval := ⟨SInt.negate xI.hi, SInt.negate xI.hi⟩
    match expNegNonnegChecked negPt with
    | none => none
    | some e => some e.hi

/-- Outward `2^60` enclosure of `gaussianPDFReal 0 1 u` for any real `u` enclosed by `uI`. -/
def gaussPDFNonnegChecked (uI : DInterval) : Option DInterval :=
  match expNegNonnegChecked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => none
  | some e => forceCountDI (DInterval.mul phi0DI e) fun out => some out

/-- Outward `2^60` enclosure of `gaussianCDF u` for arbitrary `u ≥ 0` enclosed by `uI`. -/
def gaussCDFNonnegAnyChecked (uI : DInterval) : Option DInterval :=
  if uI.nonnegGuard && SInt.ble SInt.zero uI.hi then
    let halfDI := DInterval.ofURat ⟨1, 2⟩
    let oneDI := DInterval.ofNat 1
    let sevenHalvesHi := (DInterval.ofURat ⟨7, 2⟩).hi
    if SInt.ble uI.hi sevenHalvesHi then
      let m := gaussHalfIntOrder uI.hi
      let (loInt, uPow2m, d2m) :=
        gaussHalfIntLoop (DInterval.sq uI) (Nat.mul 2 m) 0 uI 1 DInterval.zero
      let loPos : DInterval := ⟨SInt.maxZero loInt.lo, SInt.maxZero loInt.hi⟩
      let hiInt :=
        DInterval.add loInt (DInterval.divNat uPow2m (Nat.mul d2m (Nat.add (Nat.mul 4 m) 1)))
      let loCDF := (DInterval.add halfDI (DInterval.mul phi0DI loPos)).lo
      let hiCDF := SInt.min oneDI.hi (DInterval.add halfDI (DInterval.mul phi0DI hiInt)).hi
      some ⟨loCDF, hiCDF⟩
    else if uI.posGuard then
      let uLoPt : DInterval := ⟨uI.lo, uI.lo⟩
      match gaussPDFNonnegChecked uLoPt with
      | none => none
      | some pdfLo =>
        let tail := DInterval.divPos pdfLo uLoPt
        some ⟨(DInterval.sub oneDI tail).lo, oneDI.hi⟩
    else none
  else none

/-- Lower bound `SInt` on `gaussianCDF (num / √den)` across arbitrary `num` in `numI` and `den > 0` in `denI`. -/
def normalLowerAnyDI (numI denI : DInterval) : Option SInt :=
  match DInterval.sqrtChecked denI with
  | none => none
  | some sr =>
    if sr.posGuard then
      if SInt.ble SInt.zero numI.lo then
        let srHiPt : DInterval := ⟨sr.hi, sr.hi⟩
        if srHiPt.posGuard then
          let u := DInterval.divPos ⟨numI.lo, numI.lo⟩ srHiPt
          let uLo := SInt.maxZero u.lo
          match gaussCDFNonnegAnyChecked ⟨uLo, uLo⟩ with
          | none => none
          | some c => some c.lo
        else none
      else
        let negLo := SInt.negate numI.lo
        let u := DInterval.divPos ⟨negLo, negLo⟩ ⟨sr.lo, sr.lo⟩
        match gaussCDFNonnegAnyChecked ⟨u.hi, u.hi⟩ with
        | none => none
        | some c => some (DInterval.sub (DInterval.ofNat 1) c).lo
    else none

/-! ## 2. Common-Denominator Dyadic Midpoint Box (`Box5Shift`) and Certificate Trees -/

/-- Shifted 5D box `[pL, pU] × [lamL, lamU] × [alL, alU] × [uShiftL, uShiftU] × [a0L, a0U]`
with `u = uShift - 1 / 2 ∈ [-1 / 2, 1 / 2]` (`uShift ∈ [0, 1]`) and common axis denominators. -/
structure Box5Shift where
  pL : URat
  pU : URat
  lamL : URat
  lamU : URat
  alL : URat
  alU : URat
  uShiftL : URat
  uShiftU : URat
  a0L : URat
  a0U : URat
deriving Repr, DecidableEq

/-- Converts `q : URat` (`uShift ∈ [0, 1]`) to exact `u = q - 1 / 2 : SRat`. -/
@[inline] def uShiftToSRat (q : URat) : SRat :=
  let n2 := Nat.mul 2 q.num
  let d2 := Nat.mul 2 q.den
  if Nat.blt n2 q.den then
    ⟨true, Nat.sub q.den n2, d2⟩
  else
    ⟨false, Nat.sub n2 q.den, d2⟩

/-- Exact common-denominator dyadic midpoint bisection of `(lo, hi : URat)` (`lo.den == hi.den`). -/
@[inline] def splitURatMidCommon (lo hi : URat) : (URat × URat) × (URat × URat) :=
  let s := Nat.add lo.num hi.num
  let d := lo.den
  if Nat.beq (Nat.mod s 2) 0 then
    let m : URat := ⟨Nat.div s 2, d⟩
    ((lo, m), (m, hi))
  else
    let d2 := Nat.mul 2 d
    let m : URat := ⟨s, d2⟩
    ((⟨Nat.mul 2 lo.num, d2⟩, m), (m, ⟨Nat.mul 2 hi.num, d2⟩))

/-- Bisects `b : Box5Shift` at its exact midpoint along `axis ∈ {0, 1, 2, 3, 4}`. -/
def splitBox5ShiftMid (b : Box5Shift) (axis : Nat) : Option (Box5Shift × Box5Shift) :=
  match axis with
  | 0 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommon b.pL b.pU
    some ({ b with pL := l0, pU := m0 }, { b with pL := m1, pU := r1 })
  | 1 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommon b.lamL b.lamU
    some ({ b with lamL := l0, lamU := m0 }, { b with lamL := m1, lamU := r1 })
  | 2 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommon b.alL b.alU
    some ({ b with alL := l0, alU := m0 }, { b with alL := m1, alU := r1 })
  | 3 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommon b.uShiftL b.uShiftU
    some ({ b with uShiftL := l0, uShiftU := m0 }, { b with uShiftL := m1, uShiftU := r1 })
  | 4 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommon b.a0L b.a0U
    some ({ b with a0L := l0, a0U := m0 }, { b with a0L := m1, a0U := r1 })
  | _ => none

/-- General-`n` leaf certification modes across `30 ≤ n ≤ 39`. -/
inductive FiniteLeafMode where
  | emptyThetaVar : FiniteLeafMode
  | emptyBetaVar : FiniteLeafMode
  | emptyBetaAlpha : FiniteLeafMode
  | emptyAllocVar : FiniteLeafMode
  | emptyPhase : FiniteLeafMode
  | emptyNegBudget : FiniteLeafMode
  | emptyPhaseResource : FiniteLeafMode
  | emptySupportVar : FiniteLeafMode
  | emptySharpGap : FiniteLeafMode
  | emptySharpBox : FiniteLeafMode
  | emptyRhoBranch : FiniteLeafMode
  | emptyRhoUpper : FiniteLeafMode
  | emptyVarId : FiniteLeafMode
  | emptyJointCubics : List Nat → FiniteLeafMode
  | fast : FiniteLeafMode
  | coupledZero : Nat → FiniteLeafMode
  | ownSingle : Nat → FiniteLeafMode
  | coupled : Nat → DualWeights5 → FiniteLeafMode
  | normalized : Nat → NormPieceCert → NormPieceCert → FiniteLeafMode
deriving Repr, DecidableEq

/-- Compact leaf witness storing optional monotone `sharpLowerDI` cuts, termwise `boxSharpLowerDI`
cuts, and closing `FiniteLeafMode`. -/
structure FiniteLeafCert where
  monoCuts : List (Bool × SInt)
  sharpCuts : List (Bool × SInt)
  mode : FiniteLeafMode
deriving Repr, DecidableEq

/-- Compact dyadic midpoint subdivision tree for general-`n` count panels. -/
inductive FiniteCountTree where
  | leaf : FiniteLeafCert → FiniteCountTree
  | split : Nat → FiniteCountTree → FiniteCountTree → FiniteCountTree
deriving Repr, DecidableEq

/-- Signed phase-quadratic defect bound `(997 / 15000) * n * D ≤ A + F_± |H| - Q H^2`. -/
structure FiniteQuadSpec where
  a : SRat
  fPlus : SRat
  fMinus : SRat
  qBudget : URat
deriving Repr, DecidableEq

/-- Positivity and validity guards on `FiniteQuadSpec`. -/
@[inline] def FiniteQuadSpec.valid (q : FiniteQuadSpec) : Bool :=
  q.a.valid && q.fPlus.valid && q.fMinus.valid && q.qBudget.pos

/-- Parameterized specification for general-`n` count-forest verification (`30 ≤ n ≤ 39`). -/
structure FiniteCountSpec where
  n : Nat
  scoreCap : URat
  pL : URat
  pU : URat
  lamMax : URat
  d0 : URat
  rhoLo : URat
  rhoHi : URat
  rNeg : URat
  rPos : URat
  outer0 : URat
  outer1 : URat
  hMinus : URat
  hPlus : URat
  dCap : URat
  bCharge : URat
  gCharge : URat
  hCharge : URat
  gapA : URat
  gapB : URat
  quads : List FiniteQuadSpec
  thetaHiOpt : Option URat
  betaOpt : Option (SRat × SRat)
  useAlloc : Bool
deriving Repr, DecidableEq

/-- Root `Box5Shift` of `spec : FiniteCountSpec` with common axis denominators. -/
def FiniteCountSpec.rootBoxShift (spec : FiniteCountSpec) : Box5Shift :=
  { pL := spec.pL
  , pU := spec.pU
  , lamL := ⟨0, spec.lamMax.den⟩
  , lamU := spec.lamMax
  , alL := ⟨0, 1⟩
  , alU := ⟨1, 1⟩
  , uShiftL := ⟨0, 1⟩
  , uShiftU := ⟨1, 1⟩
  , a0L := ⟨0, spec.d0.den⟩
  , a0U := spec.d0 }

/-- Validity guard on `FiniteCountSpec`, including common root denominator `pL.den == pU.den`
and nearest-count coverage `1 / 4 + lamMax / n < 1`, `0 ≤ n * pL - hMinus`, `n * pU + hPlus ≤ n`. -/
def FiniteCountSpec.valid (spec : FiniteCountSpec) : Bool :=
  Nat.ble 2 spec.n &&
  spec.scoreCap.pos &&
  spec.pL.pos && spec.pU.valid && Nat.beq spec.pL.den spec.pU.den &&
  URat.leVal spec.pL spec.pU && URat.leVal spec.pU ⟨99, 100⟩ &&
  spec.lamMax.pos && spec.d0.pos &&
  URat.ltVal spec.d0 ⟨1, 2⟩ &&
  spec.rhoLo.pos && URat.leVal ⟨1, 1⟩ spec.rhoLo &&
  spec.rhoHi.pos && URat.leVal spec.rhoLo spec.rhoHi &&
  spec.rNeg.pos && spec.rPos.pos &&
  spec.outer0.pos && spec.outer1.pos &&
  spec.hMinus.valid && spec.hPlus.valid &&
  spec.dCap.valid &&
  spec.bCharge.valid && spec.gCharge.pos && spec.hCharge.valid &&
  spec.gapA.valid && spec.gapB.valid &&
  allBoolList FiniteQuadSpec.valid spec.quads &&
  (match spec.thetaHiOpt with
   | none => true
   | some th => th.valid && URat.ltVal th ⟨1, 1⟩) &&
  (match spec.betaOpt with
   | none => true
   | some (bl, bh) => bl.valid && bh.valid && SRat.leVal bl bh) &&
  -- Nearest-count coverage (`z ∈ [0, n] ⊂ (-1/2, n + 1/2)` via `signScaleH < 1`):
  URat.ltVal spec.lamMax ⟨Nat.mul 3 spec.n, 4⟩ &&
  URat.leVal spec.hMinus ⟨Nat.mul spec.n spec.pL.num, spec.pL.den⟩ &&
  URat.leVal ⟨Nat.add (Nat.mul (Nat.mul spec.n spec.pU.num) spec.hPlus.den)
                      (Nat.mul spec.hPlus.num spec.pU.den),
              Nat.mul spec.pU.den spec.hPlus.den⟩ ⟨spec.n, 1⟩

/-! ## 3. General-`n` Binomial, Quadratic-Cap, Sharp-Gate, and Allocation Helpers -/

/-- `O(j)` C++ kernel-fast binomial coefficient `C(n, j)` avoiding `Nat.choose`'s exponential
Pascal recursion in kernel WHNF. -/
def fastChoose : Nat → Nat → Nat
  | _, 0 => 1
  | n, j + 1 => Nat.div (Nat.mul (fastChoose n j) (Nat.sub n j)) (Nat.add j 1)

/-- Outward `DInterval` enclosure of `signBinomWeight n p j = C(n, j) p^j (1 - p)^(n - j)`. -/
def binomNTermDI (n : Nat) (pI : DInterval) (j : Nat) : DInterval :=
  let one := DInterval.ofNat 1
  DInterval.mulNat (fastChoose n j)
    (DInterval.mul (DInterval.pow pI j) (DInterval.pow (DInterval.sub one pI) (Nat.sub n j)))

/-- Outward `(lo, hi)` bounds on `signBinomWeight n p j` across `p ∈ [pl, pu]`. -/
def binomNMassBoundsDI (n : Nat) (pl pu : URat) (j : Nat) : SInt × SInt :=
  let va := binomNTermDI n (DInterval.ofURat pl) j
  let vb := binomNTermDI n (DInterval.ofURat pu) j
  let lo := SInt.min va.lo vb.lo
  let hi0 := SInt.max va.hi vb.hi
  let mode : URat := ⟨j, n⟩
  let hi :=
    if URat.leVal pl mode && URat.leVal mode pu then
      SInt.max hi0 (binomNTermDI n (DInterval.ofURat mode) j).hi
    else hi0
  (lo, hi)

/-- Accumulator `∑_{r = 0}^{cnt - 1} (binomNTermDI n plI r).hi`. -/
def binomNCumHiAux (n : Nat) (plI : DInterval) : Nat → SInt
  | 0 => SInt.zero
  | r + 1 => SInt.add (binomNCumHiAux n plI r) (binomNTermDI n plI r).hi

/-- Outward `DInterval` enclosure of `∑_{r = 0}^{cnt - 1} signBinomWeight n pm r`. -/
def binomNCdfMidAux (n : Nat) (pmI : DInterval) : Nat → DInterval
  | 0 => DInterval.zero
  | r + 1 => DInterval.add (binomNCdfMidAux n pmI r) (binomNTermDI n pmI r)

/-- Evaluates an upper bound on `A + f * x - Q * x^2` over `x ∈ [l, h]` (`0 ≤ l ≤ h`, `Q > 0`)
for signed `A, f : SRat`. -/
def evalSignedConcaveQuadHiDI (aS fS : SRat) (qU : URat) (l h : SInt) : Option SInt :=
  let aI := DInterval.ofSRat aS
  let fI := DInterval.ofSRat fS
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

def evalFiniteQuadSpecHiDI (q : FiniteQuadSpec) (hI : DInterval) : Option SInt :=
  if q.valid then
    let posOpt : Option SInt :=
      if SInt.ble SInt.zero hI.hi then
        evalSignedConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi
      else none
    let negHi := SInt.negate hI.lo
    let negOpt : Option SInt :=
      if SInt.ble SInt.zero negHi then
        evalSignedConcaveQuadHiDI q.a q.fMinus q.qBudget (SInt.maxZero (SInt.negate hI.hi)) negHi
      else none
    match posOpt, negOpt with
    | some p, some ng => some (SInt.max p ng)
    | some p, none => some p
    | none, some ng => some ng
    | none, none => none
  else none

def maxFiniteQuadSpecsHiDI (hI : DInterval) : List FiniteQuadSpec → Option SInt
  | [] => none
  | [q] => evalFiniteQuadSpecHiDI q hI
  | q :: rest =>
    match evalFiniteQuadSpecHiDI q hI, maxFiniteQuadSpecsHiDI hI rest with
    | some v1, some v2 => some (SInt.max v1 v2)
    | _, _ => none

/-- Upper bound `SInt` on `supportGapDefect P` combining `dCap` with optional `quads`. -/
def quadraticCapFiniteDI (n : Nat) (dCapU : URat) (quads : List FiniteQuadSpec) (hI : DInterval) :
    Option SInt :=
  let dCapS := (DInterval.ofURat dCapU).hi
  match quads with
  | [] => some dCapS
  | _ =>
    match maxFiniteQuadSpecsHiDI hI quads with
    | none => none
    | some bestQ =>
      let scaled := (DInterval.mul (DInterval.ofURat ⟨15000, Nat.mul 997 n⟩) ⟨bestQ, bestQ⟩).hi
      some (SInt.min dCapS scaled)

/-- Positivity check for the monotone sharp-defect gates on `(a_0, a_1)` (`2 * dS < 1`). -/
def sharpGatesPosDI (plI puI vlI s0I s1I : DInterval) (o0S o1S dS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let twoDS := SInt.add dS dS
  if !SInt.blt twoDS one.lo then false
  else
    let oneSub2d := DInterval.sub one ⟨twoDS, twoDS⟩
    let termV := DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) oneSub2d
    let ssHi : DInterval := ⟨sigma10DI.hi, sigma10DI.hi⟩
    let qHi := DInterval.sub one ⟨plI.lo, plI.lo⟩
    let puHi : DInterval := ⟨puI.hi, puI.hi⟩
    let g0 := DInterval.sub
      (DInterval.sub termV
        (DInterval.mul qHi (DInterval.mul (DInterval.add ssHi (DInterval.ofNat 7)) ⟨s0I.hi, s0I.hi⟩)))
      (DInterval.mul qHi (DInterval.mul (DInterval.add ssHi one) (DInterval.sq ⟨o0S, o0S⟩)))
    let g1 := DInterval.sub
      (DInterval.sub termV
        (DInterval.mul puHi (DInterval.mul (DInterval.add ssHi (DInterval.ofNat 5)) ⟨s1I.hi, s1I.hi⟩)))
      (DInterval.mul puHi (DInterval.mul (DInterval.sub ssHi one) (DInterval.sq ⟨o1S, o1S⟩)))
    SInt.blt SInt.zero g0.lo && SInt.blt SInt.zero g1.lo

/-- Monotone sharp-defect lower bound `SInt` evaluated at `(max(a0Floor, s0/O0), max(a1Floor, s1/O1))`. -/
def sharpLowerDI (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0Floor a1Floor o0S o1S : SInt) : Option SInt :=
  let one := DInterval.ofNat 1
  let o0Pt : DInterval := ⟨o0S, o0S⟩
  let o1Pt : DInterval := ⟨o1S, o1S⟩
  if !(o0Pt.posGuard && o1Pt.posGuard &&
       SInt.ble SInt.zero a0Floor && SInt.ble SInt.zero a1Floor) then none
  else
    let a0Lo := SInt.max a0Floor (DInterval.divPos ⟨s0I.lo, s0I.lo⟩ o0Pt).lo
    let a0Hi := SInt.max a0Floor (DInterval.divPos ⟨s0I.hi, s0I.hi⟩ o0Pt).hi
    let a1Lo := SInt.max a1Floor (DInterval.divPos ⟨s1I.lo, s1I.lo⟩ o1Pt).lo
    let a1Hi := SInt.max a1Floor (DInterval.divPos ⟨s1I.hi, s1I.hi⟩ o1Pt).hi
    let s0l : DInterval := ⟨s0I.lo, s0I.lo⟩
    let s1l : DInterval := ⟨s1I.lo, s1I.lo⟩
    let a0FlPt : DInterval := ⟨a0Floor, a0Floor⟩
    let a1FlPt : DInterval := ⟨a1Floor, a1Floor⟩
    let r0S :=
      if a0FlPt.posGuard then
        SInt.min (DInterval.divPos (DInterval.sq s0l) a0FlPt).lo (DInterval.mul o0Pt s0l).lo
      else
        (DInterval.mul o0Pt s0l).lo
    let r1S :=
      if a1FlPt.posGuard then
        SInt.min (DInterval.divPos (DInterval.sq s1l) a1FlPt).lo (DInterval.mul o1Pt s1l).lo
      else
        (DInterval.mul o1Pt s1l).lo
    let inw := inwardPolyLoPt a0Lo a1Lo
    let ss : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
    let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
    let plLo : DInterval := ⟨plI.lo, plI.lo⟩
    let c0 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ss (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 7)) ⟨a0Hi, a0Hi⟩)
    let c1 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ss one))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 5)) ⟨a1Hi, a1Hi⟩)
    if SInt.ble SInt.zero inw && SInt.blt SInt.zero c0.lo && SInt.blt SInt.zero c1.lo &&
       SInt.blt (SInt.add a0Lo a1Lo) one.lo then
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
            (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨inw, inw⟩))
          (DInterval.mul plLo
            (DInterval.add (DInterval.mul s1l c1) (DInterval.mul (DInterval.sub ss one) ⟨r1S, r1S⟩))))
        (DInterval.mul qLo
          (DInterval.add (DInterval.mul s0l c0) (DInterval.mul (DInterval.add ss one) ⟨r0S, r0S⟩)))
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

/-- Applies verified monotone `sharpLowerDI` cuts `(isA1, mid)` once `sharpGatesPosDI` holds. -/
def applyMonoSharpCutsAux (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 o0S o1S dCap : SInt) : SInt → SInt → List (Bool × SInt) → Option (SInt × SInt)
  | a0Cur, a1Cur, [] => some (a0Cur, a1Cur)
  | a0Cur, a1Cur, (isA1, mid) :: rest =>
    if isA1 then
      if SInt.ble l1 mid && SInt.ble mid a1Cur then
        match sharpLowerDI plI puI vlI vhI sI s0I s1I a0l mid o0S o1S with
        | none => none
        | some vSl =>
          if SInt.blt dCap vSl then
            applyMonoSharpCutsAux plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap a0Cur mid rest
          else none
      else none
    else
      if SInt.ble a0l mid && SInt.ble mid a0Cur then
        match sharpLowerDI plI puI vlI vhI sI s0I s1I mid SInt.zero o0S o1S with
        | none => none
        | some vSl =>
          if SInt.blt dCap vSl then
            applyMonoSharpCutsAux plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap mid a1Cur rest
          else none
      else none

def applyMonoSharpCutsDI (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 o0S o1S dS dCap a0Init a1Init : SInt)
    (cuts : List (Bool × SInt)) : Option (SInt × SInt) :=
  match cuts with
  | [] => some (a0Init, a1Init)
  | _ =>
    if sharpGatesPosDI plI puI vlI s0I s1I o0S o1S dS then
      applyMonoSharpCutsAux plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap a0Init a1Init cuts
    else none

/-- Lower bound `SInt` on `(1 - α) / ((1 - p) * o0) + α / (p * o1)` across `p ∈ [pl, pu]` at endpoint `alPt`. -/
def allocCoefLoDI (plI puI alPt o0 o1 : DInterval) : Option SInt :=
  let one := DInterval.ofNat 1
  let oneSubPl := DInterval.sub one plI
  let oneSubPu := DInterval.sub one puI
  if !(o0.posGuard && o1.posGuard && plI.posGuard && puI.posGuard &&
       oneSubPl.posGuard && oneSubPu.posGuard &&
       SInt.ble SInt.zero alPt.lo && SInt.ble alPt.hi one.lo) then none
  else
    let a := DInterval.divPos (DInterval.sub one alPt) o0
    let b := DInterval.divPos alPt o1
    if SInt.ble (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨plI.lo, plI.lo⟩))).hi
                (DInterval.mul a (DInterval.sq ⟨plI.lo, plI.lo⟩)).lo then
      some (DInterval.add (DInterval.divPos a oneSubPl) (DInterval.divPos b plI)).lo
    else if SInt.ble (DInterval.mul a (DInterval.sq ⟨puI.hi, puI.hi⟩)).hi
                     (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨puI.hi, puI.hi⟩))).lo then
      some (DInterval.add (DInterval.divPos a oneSubPu) (DInterval.divPos b puI)).lo
    else
      match DInterval.sqrtChecked (DInterval.mul a b) with
      | none => none
      | some sr =>
        some (DInterval.add (DInterval.add a b) (DInterval.mulNat 2 ⟨sr.lo, sr.lo⟩)).lo

/-! ## 4. General-`n` Incoming Envelope, Centered Binomial–Gaussian MVT, and Outgoing Bounds -/

/-- Upper bound `SInt` on `(1 + r0 * (1 - α))^(n - j) * (1 + r1 * α)^j` over `α ∈ [alI.lo, ahI.hi]`. -/
def maxMgfNHiDI (n j : Nat) (r0S r1S : SInt) (alI ahI : DInterval) : SInt :=
  let r0 : DInterval := ⟨r0S, r0S⟩
  let r1 : DInterval := ⟨r1S, r1S⟩
  let one := DInterval.ofNat 1
  let evalAt (aa : DInterval) : SInt :=
    (DInterval.mul
      (DInterval.pow (DInterval.add one (DInterval.mul r0 (DInterval.sub one aa))) (Nat.sub n j))
      (DInterval.pow (DInterval.add one (DInterval.mul r1 aa)) j)).hi
  let baseHi := SInt.max (evalAt alI) (evalAt ahI)
  if r0.posGuard && r1.posGuard then
    let den := DInterval.mulNat n (DInterval.mul r0 r1)
    if den.posGuard then
      let num := DInterval.sub
        (DInterval.mul (DInterval.mulNat j r1) (DInterval.add one r0))
        (DInterval.mulNat (Nat.sub n j) r0)
      let st := DInterval.divPos num den
      if SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi then
        SInt.max baseHi (evalAt ⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩)
      else baseHi
    else SInt.max baseHi (evalAt ⟨alI.lo, ahI.hi⟩)
  else baseHi

/-- Own-count upper bound `SInt` on `P(W_k ≤ u)` across `u ≤ uhI.hi < 0` via Chernoff `z ∈ {2, 4, 6, 8}`. -/
def ownMgfUpperNLoopDI (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    List Nat → SInt → SInt
  | [], best => best
  | z :: zs, best =>
    let zO0 := DInterval.mulNat z o0
    let za1 := DInterval.mulNat z a1
    let cap50 := (DInterval.ofNat 50).lo
    if SInt.ble cap50 (SInt.max zO0.hi za1.hi) then
      ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best
    else
      let den0 := DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)
      if !den0.posGuard then
        ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best
      else
        match expPos64Checked zO0, expHiAnyChecked (DInterval.mulNat z uhI) with
        | some ez0, some ezUh =>
          let one := DInterval.ofNat 1
          let r0 := (DInterval.mul (DInterval.divPos hiI den0)
            (DInterval.sub (DInterval.sub ez0 one) zO0)).hi
          let r1Opt : Option SInt :=
            if a1.posGuard then
              let den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
              if !den1.posGuard then none
              else
                match expPos64Checked za1 with
                | none => none
                | some ez1 =>
                  some (DInterval.mul (DInterval.divPos hiI den1)
                    (DInterval.sub (DInterval.sub ez1 one) za1)).hi
            else if SInt.ble SInt.zero a1.lo then some SInt.zero else none
          match r1Opt with
          | none => ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best
          | some r1 =>
            let prod := maxMgfNHiDI n k r0 r1 alI ahI
            let cand := (DInterval.mul ⟨prod, prod⟩ ⟨ezUh, ezUh⟩).hi
            ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs (SInt.min best cand)
        | _, _ => ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best

def ownMgfUpperNDI (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) : SInt :=
  let oneS := (DInterval.ofNat 1).lo
  if !SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo then oneS
  else ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI [2, 4, 6, 8] oneS

def buildIncProductsNDI (n : Nat) (hiI qLo plLo o0 a1 ulI uhI : DInterval) :
    List Nat → Option (List IncMgfProd)
  | [] => some []
  | z :: zs =>
    match buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI zs with
    | none => none
    | some rest =>
      let zO0 := DInterval.mulNat z o0
      let za1 := DInterval.mulNat z a1
      let cap50 := (DInterval.ofNat 50).lo
      if SInt.ble cap50 (SInt.max zO0.hi za1.hi) then
        some rest
      else
        let den0 := DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)
        if !den0.posGuard then none
        else
          match expPos64Checked zO0, expHiAnyChecked (DInterval.mulNat z ulI),
                expHiAnyChecked (DInterval.mulNat z uhI) with
          | some ez0, some fl, some fh =>
            let one := DInterval.ofNat 1
            let r0 := (DInterval.mul (DInterval.divPos hiI den0)
              (DInterval.sub (DInterval.sub ez0 one) zO0)).hi
            if a1.posGuard then
              let den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
              if !den1.posGuard then none
              else
                match expPos64Checked za1 with
                | none => none
                | some ez1 =>
                  let r1 := (DInterval.mul (DInterval.divPos hiI den1)
                    (DInterval.sub (DInterval.sub ez1 one) za1)).hi
                  some (⟨z, r0, r1, fl, fh⟩ :: rest)
            else if SInt.ble SInt.zero a1.lo then
              some (⟨z, r0, SInt.zero, fl, fh⟩ :: rest)
            else none
          | _, _, _ => none

def evalIncMgfNCands (n j k : Nat) (alI ahI : DInterval) (curRight curVal curLip : SInt) :
    List IncMgfProd → Option (SInt × SInt × SInt)
  | [] => some (curRight, curVal, curLip)
  | pr :: prs =>
    let mgfHi := maxMgfNHiDI n j pr.r0 pr.r1 alI ahI
    match expNegNonnegChecked (DInterval.ofNat (Nat.mul pr.z (Nat.sub j k))) with
    | none => none
    | some eNeg =>
      let cHi := (DInterval.mul ⟨mgfHi, mgfHi⟩ ⟨eNeg.hi, eNeg.hi⟩).hi
      let cPt : DInterval := ⟨cHi, cHi⟩
      let rCand := (DInterval.mul cPt ⟨pr.fh, pr.fh⟩).hi
      let lVal := (DInterval.mul cPt ⟨pr.fl, pr.fl⟩).hi
      let lLip := (DInterval.mul (DInterval.mulNat pr.z cPt) ⟨pr.fh, pr.fh⟩).hi
      let nextRight := SInt.min curRight rCand
      if SInt.blt lVal curVal then
        evalIncMgfNCands n j k alI ahI nextRight lVal lLip prs
      else
        evalIncMgfNCands n j k alI ahI nextRight curVal curLip prs

def incomingLoopNDI (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (prods : List IncMgfProd) : Nat → Nat → Option (SInt × SInt × SInt)
  | 0, _ => some (SInt.zero, SInt.zero, SInt.zero)
  | rem + 1, j =>
    let direct := DInterval.add (DInterval.mulNat (Nat.sub n j) s0I) (DInterval.mulNat j s1I)
    let one := DInterval.ofNat 1
    let coupled := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat j) (DInterval.mulNat n pI))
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
          match evalIncMgfNCands n j k alI ahI r0Cand l0Val lip0 prods,
                incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods
                  rem (Nat.add j 1) with
          | some (bestR, bestL, bestLip), some (accR, accL, accLip) =>
            let (_, bjHi) := binomNMassBoundsDI n pl pu j
            let mjPt : DInterval := ⟨bjHi, bjHi⟩
            some (SInt.add (DInterval.mul mjPt ⟨bestR, bestR⟩).hi accR,
                  SInt.add (DInterval.mul mjPt ⟨bestL, bestL⟩).hi accL,
                  SInt.add (DInterval.mul mjPt ⟨bestLip, bestLip⟩).hi accLip)
          | _, _ => none
      else none
    else none

/-- Returns `(incTotal, incLeft, incLip, gaussLip)` for incoming counts `j = k + 1 .. n`. -/
def incomingPerCountNDI (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    Option (SInt × SInt × SInt × SInt) :=
  let one := DInterval.ofNat 1
  let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  let plLo : DInterval := ⟨plI.lo, plI.lo⟩
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo then
    match buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => none
    | some prods =>
      match incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods
              (Nat.sub n k) (Nat.add k 1) with
      | none => none
      | some (incR, incL, incLip) =>
        let t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
        let t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat n plI)
        let tHi := SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                            (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))
        let expDen := DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)
        if !expDen.posGuard then none
        else
          let expArg := DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen
          if SInt.blt expArg.hi (DInterval.ofNat 10).lo then
            match DInterval.sqrtChecked (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩),
                  expNegNonnegChecked expArg with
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

/-- Evaluates one endpoint `λ₀` of `centeredBinomGaussNDI`. -/
def centeredBinomGaussNEndDI (n k : Nat)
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
          let numC := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n pI)
          let twoDen := DInterval.mulNat 2 denC
          let twoDenSr := DInterval.mul twoDen srC
          if twoDen.posGuard && twoDenSr.posGuard then
            match expNegNonnegChecked (DInterval.divPos (DInterval.sq numC) twoDen) with
            | none => none
            | some ePhi =>
              let phiC := DInterval.mul phi0DI ePhi
              let one := DInterval.ofNat 1
              let termInner := DInterval.add
                (DInterval.divPos (DInterval.ofNat n) srC)
                (DInterval.divPos
                  (DInterval.mul (DInterval.mulNat n numC) (DInterval.sub one (DInterval.mulNat 2 pI)))
                  twoDenSr)
              let derivC := DInterval.add bd (DInterval.mul phiC termInner)
              let devMag := SInt.max (SInt.absVal derivC.lo) (SInt.absVal derivC.hi)
              let devS := (DInterval.mul ⟨devMag, devMag⟩ wI).hi
              let numMid := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n pmI)
              let denMid := DInterval.add (DInterval.mulNat n vmI) lamEnd
              match normalLowerAnyDI numMid denMid with
              | none => none
              | some normMidLo =>
                some (SInt.add (DInterval.sub cdfMid ⟨normMidLo, normMidLo⟩).hi devS)
          else none
        else none
    else none
  else none

/-- Upper bound `SInt` on `signBinomCDF n k p - Φ((k + ul - n p) / √(n p (1 - p) + λ))`
over `p ∈ [pl, pu]` and `λ ∈ [lo, hi]`. -/
def centeredBinomGaussNDI (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI ulI nVl nVh : DInterval) : Option SInt :=
  let pmI := DInterval.divNat (DInterval.add plI puI) 2
  let wI := DInterval.divNat (DInterval.sub puI plI) 2
  let one := DInterval.ofNat 1
  let oneSubP := DInterval.sub one pI
  if oneSubP.posGuard then
    let cdfMid := binomNCdfMidAux n pmI (Nat.add k 1)
    let (bkLo, bkHi) := binomNMassBoundsDI n pl pu k
    let bd := DInterval.neg
      (DInterval.divPos (DInterval.mulNat (Nat.sub n k) ⟨bkLo, bkHi⟩) oneSubP)
    let vmI := DInterval.mul pmI (DInterval.sub one pmI)
    match centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh loI,
          centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh hiI with
    | some ansLo, some ansHi => some (SInt.max ansLo ansHi)
    | _, _ => none
  else none

/-- Buffer table `B` for `.ownSingle` (`bIdx ∈ 0..14`). -/
def finiteSingleBufferAt : Nat → URat
  | 0 => ⟨0, 1⟩
  | 1 => ⟨1, 400⟩
  | 2 => ⟨1, 200⟩
  | 3 => ⟨1, 100⟩
  | 4 => ⟨1, 50⟩
  | 5 => ⟨3, 100⟩
  | 6 => ⟨1, 25⟩
  | 7 => ⟨1, 20⟩
  | 8 => ⟨3, 40⟩
  | 9 => ⟨1, 10⟩
  | 10 => ⟨3, 20⟩
  | 11 => ⟨1, 5⟩
  | 12 => ⟨3, 10⟩
  | 13 => ⟨1, 2⟩
  | _ => ⟨1, 1⟩

/-- Own-count single-event upper bound (`own_cdf` buffer `B` branch) at `bIdx`. -/
def ownCdfSingleNDI (n k bIdx : Nat) (uhI s0 s1 : DInterval) (o1S a0S a1S : SInt) : Option SInt :=
  if Nat.beq k 0 then none
  else
    let one := DInterval.ofNat 1
    let oneS := one.lo
    let bU := finiteSingleBufferAt bIdx
    let bI_buf := DInterval.ofURat bU
    let a0Pt : DInterval := ⟨a0S, a0S⟩
    let a1Pt : DInterval := ⟨a1S, a1S⟩
    let o1Pt : DInterval := ⟨o1S, o1S⟩
    let bThresh := DInterval.add (DInterval.add uhI bI_buf)
      (DInterval.mulNat (Nat.sub k 1) a1Pt)
    let probLo : SInt :=
      if SInt.blt bThresh.hi (SInt.negate a1S) then oneS
      else if SInt.ble o1S bThresh.hi then SInt.zero
      else
        let bHiPt : DInterval := ⟨bThresh.hi, bThresh.hi⟩
        let num := DInterval.sub ⟨s1.lo, s1.lo⟩ (DInterval.mul a1Pt bHiPt)
        let den := DInterval.mul (DInterval.add o1Pt a1Pt) (DInterval.sub o1Pt bHiPt)
        if den.posGuard then
          SInt.maxZero (SInt.min oneS (DInterval.divPos num den).lo)
        else SInt.zero
    let oneSubP := DInterval.sub one ⟨probLo, probLo⟩
    let powHi := (DInterval.pow ⟨oneSubP.hi, oneSubP.hi⟩ k).hi
    let unionLo := SInt.maxZero (SInt.sub oneS powHi)
    let v0Hi := (DInterval.mulNat (Nat.sub n k) s0).hi
    let bufLo : SInt :=
      if Nat.beq bU.num 0 then
        if SInt.ble v0Hi SInt.zero then oneS else SInt.zero
      else
        let b2 := DInterval.sq bI_buf
        let den1 := DInterval.add ⟨v0Hi, v0Hi⟩ b2
        let den2 := DInterval.add bI_buf (DInterval.mulNat (Nat.sub n k) a0Pt)
        let c1 := if den1.posGuard then (DInterval.divPos b2 den1).lo else SInt.zero
        let c2 := if den2.posGuard then (DInterval.divPos bI_buf den2).lo else SInt.zero
        SInt.max c1 c2
    let bestLo := (DInterval.mul ⟨unionLo, unionLo⟩ ⟨bufLo, bufLo⟩).lo
    some (SInt.sub oneS bestLo)

/-! ## 5. General-`n` Farkas Joint-Cubic Helpers & Leaf / Forest Verifiers -/

/-- General-`n` degree-4 Bernstein upper control vector `baseB` for `.coupled` and `.normalized`. -/
def buildLeafQuarticBaseBNDI (n k : Nat)
    (ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt : DInterval)
    (bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS : SInt) : Coeffs5SInt :=
  let one := DInterval.ofNat 1
  let driftS := SInt.sub incLipS gaussLipS
  let driftI : DInterval := ⟨driftS, driftS⟩
  let baseIntS := SInt.add (SInt.min (SInt.sub cumBkHi normLoS) centHiS) incLeftS
  let interI := DInterval.sub ⟨baseIntS, baseIntS⟩ (DInterval.mul driftI ulI)
  let massLo : DInterval := ⟨bkLo, bkLo⟩
  let j4 := DInterval.add
    (DInterval.mulNat (Nat.sub n k) (DInterval.sq s0))
    (DInterval.mulNat k (DInterval.sq s1))
  let suppCost := DInterval.add
    (DInterval.mulNat (Nat.sub n k) (DInterval.mul (DInterval.mul o0 a0Pt) s0))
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

/-- General-`n` coupled Bernstein upper bound across `i = 0..4`. -/
def evalCoupledBernsteinNHi (n k : Nat) (m0Box m1Box : DInterval)
    (planes : List (DInterval × DInterval × DInterval))
    (baseB : Coeffs5SInt) (ulI uhI massLo a0Pt o0 a1 o1Pt denomQ : DInterval)
    (dw : DualWeights5) : SInt :=
  let stepI (i : Nat) : SInt :=
    let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i (DInterval.sub uhI ulI)) 4)
    let cxI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
        (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
    let cyI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat k massLo)
        (DInterval.sub (DInterval.sub o1Pt a1) (DInterval.mulNat 4 phI))) denomQ
    evalDualLinearHiDI m0Box m1Box planes (baseB.get i) cxI cyI (dw.get i)
  SInt.max (SInt.max (SInt.max (SInt.max (stepI 0) (stepI 1)) (stepI 2)) (stepI 3)) (stepI 4)

/-- General-`n` check of all 5 Bernstein indices on one active `normalized` piece (`≤ 0`). -/
def checkNormPieceN (n k : Nat) (isPiece2 : Bool) (m0Box m1Box : DInterval)
    (planesP : List (DInterval × DInterval × DInterval))
    (baseB : Coeffs5SInt) (ulI uhI massLo a0Pt o0 a1 o1Pt denomQ : DInterval)
    (sqNHi capDI : DInterval) (rhoLoS offsetLoS : SInt) (cDen cxRho cyRho : DInterval)
    (dw : DualWeights5) : Bool :=
  let checkI (i : Nat) : Bool :=
    let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i (DInterval.sub uhI ulI)) 4)
    let cxI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
        (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
    let cyI := DInterval.divPos
      (DInterval.mul (DInterval.mulNat k massLo)
        (DInterval.sub (DInterval.sub o1Pt a1) (DInterval.mulNat 4 phI))) denomQ
    let basePt : DInterval := ⟨baseB.get i, baseB.get i⟩
    if !isPiece2 then
      let b1 := (DInterval.sub (DInterval.mul sqNHi basePt)
        (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi
      let ub := evalDualLinearHiDI m0Box m1Box planesP b1
        (DInterval.mul sqNHi cxI) (DInterval.mul sqNHi cyI) (dw.get i)
      SInt.ble ub SInt.zero
    else
      let b2 := (DInterval.sub (DInterval.mul sqNHi basePt)
        (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi
      let ub := evalDualLinearHiDI m0Box m1Box planesP b2
        (DInterval.sub (DInterval.mul sqNHi cxI) (DInterval.mul cDen cxRho))
        (DInterval.sub (DInterval.mul sqNHi cyI) (DInterval.mul cDen cyRho)) (dw.get i)
      SInt.ble ub SInt.zero
  checkI 0 && checkI 1 && checkI 2 && checkI 3 && checkI 4

/-- Stage 4 mode dispatch for `FiniteLeafMode` after Binomial / Gaussian / incoming precomputation. -/
def checkFiniteLeafStage4ModeDI (spec : FiniteCountSpec) (k : Nat) (mode : FiniteLeafMode)
    (plI puI vlLo vhHi _sI ulI uhI s0 s1 vInt o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
     bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  let rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  let h3LoPt : DInterval := ⟨h3Lo, h3Lo⟩
  match DInterval.sqrtChecked (DInterval.ofNat n) with
  | none => false
  | some sqrtND =>
    if !(rhoLoPt.posGuard && h3LoPt.posGuard && sqrtND.posGuard) then false
    else
      let sqNHi : DInterval := ⟨sqrtND.hi, sqrtND.hi⟩
      let multHiS := (DInterval.divPos sqNHi rhoLoPt).hi
      let capDI := DInterval.ofURat spec.scoreCap
      let a0Pt : DInterval := ⟨a0S, a0S⟩
      let a1Pt : DInterval := ⟨a1S, a1S⟩
      let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
      let massLo : DInterval := ⟨bkLo, bkLo⟩
      let checkUpperS (upS : SInt) : Bool :=
        let ownLossLo :=
          (DInterval.mul massLo ⟨SInt.sub one.lo upS, SInt.sub one.lo upS⟩).lo
        let d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
        let d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
        let diff := SInt.maxZero (SInt.min d1 d2)
        let sc := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨diff, diff⟩).hi
        SInt.ble sc capDI.lo
      match mode with
      | .fast => checkUpperS cheapS
      | .coupledZero aa20 =>
        if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
        else
          let aa := DInterval.ofURat ⟨aa20, 20⟩
          let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          if !denomQ.posGuard then false
          else
            match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                  boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S with
            | some xlS, some xhS, some ylS, some yhS =>
              if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
              else
                let baseB := buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ
                  o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                let maxCoupled := evalCoupledBernsteinNHi n k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                  [] baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ ⟨[], [], [], [], []⟩
                let maxPos := SInt.maxZero maxCoupled
                let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
                SInt.ble scS capDI.lo
            | _, _, _, _ => false
      | .ownSingle bIdx =>
        match ownCdfSingleNDI n k bIdx uhI s0 s1 o1S a0S a1S with
        | none => false
        | some upB => checkUpperS (SInt.min cheapS upB)
      | .emptyJointCubics ws =>
        match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
              boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S with
        | some xlS, some xhS, some ylS, some yhS =>
          if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
          else
            let (planes, _) := buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
              h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
            checkDualEmptyDI ⟨xlS, xhS⟩ ⟨ylS, yhS⟩ planes ws
        | _, _, _, _ => false
      | .coupled aa20 dw =>
        if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
        else
          let aa := DInterval.ofURat ⟨aa20, 20⟩
          let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          if !denomQ.posGuard then false
          else
            match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                  boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S with
            | some xlS, some xhS, some ylS, some yhS =>
              if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
              else
                let m0Box : DInterval := ⟨xlS, xhS⟩
                let m1Box : DInterval := ⟨ylS, yhS⟩
                let (planes, _) := buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
                  h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
                let baseB := buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ
                  o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                let maxCoupled := evalCoupledBernsteinNHi n k m0Box m1Box
                  planes baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ dw
                let maxPos := SInt.maxZero maxCoupled
                let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
                SInt.ble scS capDI.lo
            | _, _, _, _ => false
      | .normalized aa20 p1 p2 =>
        if !(Nat.ble 1 aa20 && quarticKDI.posGuard) then false
        else
          let aa := DInterval.ofURat ⟨aa20, 20⟩
          let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
          if !denomQ.posGuard then false
          else
            match boundedCubicLoDI s0 o0S, cubicUpperHiDI s0 a0S,
                  boundedCubicLoDI s1 a1S, cubicUpperHiDI s1 o1S with
            | some xlS, some xhS, some ylS, some yhS =>
              if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
              else
                let m0Box : DInterval := ⟨xlS, xhS⟩
                let m1Box : DInterval := ⟨ylS, yhS⟩
                let (planes, offsetLoS) := buildGeneralLeafPlanesDI spec.rhoHi plI puI vlLo vhHi
                  s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
                let baseB := buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ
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
                let ok1 := match p1 with
                  | .empty ws => checkDualEmptyDI m0Box m1Box planesP1 ws
                  | .active dw =>
                    checkNormPieceN n k false m0Box m1Box planesP1
                      baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                      sqNHi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
                let ok2 := match p2 with
                  | .empty ws => checkDualEmptyDI m0Box m1Box planesP2 ws
                  | .active dw =>
                    checkNormPieceN n k true m0Box m1Box planesP2
                      baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                      sqNHi capDI rhoLoS offsetLoS cDen cxRho cyRho dw
                ok1 && ok2
            | _, _, _, _ => false
      | _ => false

/-- Stage 4 wrapper handling `.emptyVarId` and precomputing Binomial/Gaussian/incoming terms. -/
def checkFiniteLeafStage4DI (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  let nVl := DInterval.mulNat n vlLo
  let nVh := DInterval.mulNat n vhHi
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if !nV.posGuard then false
  else
    let vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat n pI))
            (DInterval.sub alphaI pI)) nV))
    let vLo := SInt.maxZero vRaw.lo
    let vHi := vRaw.hi
    let vSum := DInterval.add (DInterval.mulNat (Nat.sub n k) s0) (DInterval.mulNat k s1)
    match mode with
    | .emptyVarId =>
      SInt.blt vHi vSum.lo || SInt.blt vSum.hi vLo
    | _ =>
      if !(SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) then false
      else
        let vInt : DInterval := ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩
        let bkLo := (binomNMassBoundsDI n pL pU k).1
        let cumBkHi := binomNCumHiAux n plI (Nat.add k 1)
        let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
        let plLo : DInterval := ⟨plI.lo, plI.lo⟩
        let a1Pt : DInterval := ⟨a1S, a1S⟩
        let cheapS : SInt :=
          if SInt.blt uhI.hi SInt.zero then
            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
            let chCant := if denCh.posGuard then (DInterval.divPos vMaxPt denCh).hi else one.lo
            let chMgf := ownMgfUpperNDI n k hiI qLo plLo o0 a1Pt alI ahI uhI
            SInt.min chCant chMgf
          else one.lo
        let numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
        let denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
        match incomingPerCountNDI n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
                ulI uhI s0 s1 o0 a1Pt nVl nVh,
              normalLowerAnyDI numNorm denNorm,
              centeredBinomGaussNDI n k pL pU plI puI pI loI hiI ulI nVl nVh with
        | some (incS, incLeftS, incLipS, gaussLipS), some normLoS, some centHiS =>
          checkFiniteLeafStage4ModeDI spec k mode
            plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
            a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
            bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
        | _, _, _ => false

/-- Stage 3 support/variance, sharp-cut, and third-moment stage on `b : Box5Shift`. -/
def checkFiniteLeafStage3DI (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let o0S := SInt.min (DInterval.ofURat spec.outer0).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi
  let o1S := SInt.min (DInterval.ofURat spec.outer1).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHi, srHi⟩)
      (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  let o0 : DInterval := ⟨o0S, o0S⟩
  let o1 : DInterval := ⟨o1S, o1S⟩
  let oneSubP := DInterval.sub one pI
  let rlI := DInterval.ofURat spec.rhoLo
  let rhI := DInterval.ofURat spec.rhoHi
  let lamMaxI := DInterval.ofURat spec.lamMax
  let d0I := DInterval.ofURat spec.d0
  let gChI := DInterval.ofURat spec.gCharge
  if !(o0.posGuard && o1.posGuard && pI.posGuard && oneSubP.posGuard &&
       lamMaxI.posGuard && gChI.posGuard) then false
  else
    let loPt : DInterval := ⟨loI.lo, loI.lo⟩
    let budgetHi := (DInterval.sub
      (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
      (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi
    match cert.mode with
    | .emptyPhaseResource => SInt.blt budgetHi SInt.zero
    | _ =>
      if !SInt.ble SInt.zero budgetHi then false
      else
        let dAffS := (DInterval.mul d0I
          (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
        let dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
        let dS := SInt.min dAffS dBudS
        if SInt.blt dS SInt.zero then
          match cert.mode with
          | .emptySupportVar => true
          | _ => false
        else
          let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
          let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
          let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
            (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLo, srLo⟩)).hi
          let sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
            (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLo, srLo⟩)).hi
          let a0lS := SInt.max (DInterval.ofURat b.a0L).lo
            (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
          let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
          let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
          let a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
          if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then
            match cert.mode with
            | .emptySupportVar => true
            | _ => false
          else
            let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
            let s1Hi1 := SInt.min s1Init.hi
              (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
            if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then
              match cert.mode with
              | .emptySupportVar => true
              | _ => false
            else if !(SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) then false
            else
              let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
              let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
              match cert.mode with
              | .emptySharpGap =>
                if sharpGatesPosDI plI puI vlI s0Mid s1Mid o0S o1S dS then
                  match sharpLowerDI plI puI vlI vhI sI s0Mid s1Mid a0lS SInt.zero o0S o1S with
                  | some vSl => SInt.blt dCapS vSl
                  | none => false
                else false
              | _ =>
                match applyMonoSharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                        a0lS l1S o0S o1S dS dCapS a0hS a1InitS cert.monoCuts with
                | none => false
                | some (a0MonoS, a1MonoS) =>
                  match applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
                          a0lS l1S dS dCapS a0MonoS a1MonoS cert.sharpCuts with
                  | none => false
                  | some (a0S, a1S) =>
                    match cert.mode with
                    | .emptySharpBox =>
                      match boxSharpLowerDI plI puI vlI vhI sI s0Mid s1Mid
                              a0lS a0S l1S a1S dS with
                      | some vBsl => SInt.blt dCapS vBsl
                      | none => false
                    | _ =>
                      let a0Pt : DInterval := ⟨a0S, a0S⟩
                      let a1Pt : DInterval := ⟨a1S, a1S⟩
                      let s0Hi2 := SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi
                      let s1Hi2 := SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi
                      if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2) then
                        match cert.mode with
                        | .emptySupportVar => true
                        | _ => false
                      else
                        let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
                        let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
                        let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                        let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                        match boundedCubicLoDI s0 a0S, boundedCubicLoDI s1 a1S,
                              cubicUpperHiDI s0 o0S, cubicUpperHiDI s1 o1S,
                              DInterval.sqrtChecked
                                (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3),
                              DInterval.sqrtChecked
                                (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                        | some c0S, some c1S, some c0uS, some c1uS, some h3HiD, some h3LoD =>
                          let h3Hi := h3HiD.hi
                          let h3Lo := h3LoD.lo
                          let h3HiPt : DInterval := ⟨h3Hi, h3Hi⟩
                          let h3LoPt : DInterval := ⟨h3Lo, h3Lo⟩
                          if !(h3HiPt.posGuard && h3LoPt.posGuard && vlLo.posGuard) then false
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
                            let rhoLoS := SInt.max rlI.lo
                              (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo
                            let qC0u :=
                              if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
                              else DInterval.sub one ⟨plI.lo, plI.lo⟩
                            let pC1u : DInterval :=
                              if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
                            let rawHi := DInterval.add
                              (DInterval.add
                                (DInterval.add
                                  (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
                                  (DInterval.mul (DInterval.mulNat 3 vhHi)
                                    (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
                                (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
                              (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
                            let rawHiPos := SInt.maxZero rawHi.hi
                            let rhoLawHiS := (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi
                            match cert.mode with
                            | .emptyRhoUpper =>
                              SInt.blt rawHi.hi SInt.zero || SInt.blt rhoLawHiS rlI.lo
                            | .emptyRhoBranch =>
                              SInt.blt (SInt.min rhI.hi rhoLawHiS) rhoLoS
                            | _ =>
                              checkFiniteLeafStage4DI spec k b.pL b.pU cert.mode
                                plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI
                                sI s0 s1 o0 o1 a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo
                                rhoLoS c0uS c1uS
                        | _, _, _, _, _, _ => false

/-- Optional Stage 1 `θ` / `β` / allocation contractions on `(loS, hiS, alI, ahI, alphaI)`. -/
inductive Stage1ContractOut where
  | emptyTheta : Stage1ContractOut
  | emptyBetaVar : Stage1ContractOut
  | emptyBetaAlpha : Stage1ContractOut
  | emptyAlloc : Stage1ContractOut
  | fail : Stage1ContractOut
  | ok (loS hiS : SInt) (alI ahI alphaI : DInterval) : Stage1ContractOut

def applyAllocCapDI (spec : FiniteCountSpec) (plI puI alI ahI : DInterval) (loS hiS : SInt) :
    Option (Bool × SInt) :=
  if !spec.useAlloc then some (false, hiS)
  else
    let o0Cfg := DInterval.ofURat spec.outer0
    let o1Cfg := DInterval.ofURat spec.outer1
    let d0I := DInterval.ofURat spec.d0
    let lamMaxI := DInterval.ofURat spec.lamMax
    let nD0 := DInterval.mulNat spec.n d0I
    if !(lamMaxI.posGuard && nD0.posGuard) then none
    else
      match allocCoefLoDI plI puI alI o0Cfg o1Cfg,
            allocCoefLoDI plI puI ahI o0Cfg o1Cfg with
      | some cL, some cH =>
        let cMin := SInt.min cL cH
        let allocDen := DInterval.add (DInterval.invPos lamMaxI)
          (DInterval.divPos ⟨cMin, cMin⟩ nD0)
        if allocDen.posGuard then
          let hiNew := SInt.min hiS (DInterval.invPos allocDen).hi
          some (SInt.blt hiNew loS, hiNew)
        else some (false, hiS)
      | _, _ => none

def stage1ContractDI (spec : FiniteCountSpec)
    (plI puI pI vlI vhI alI0 ahI0 alphaI0 : DInterval) (loS0 hiS0 : SInt) : Stage1ContractOut :=
  let one := DInterval.ofNat 1
  -- 1. Optional `theta` upper bound:
  let thRes : Option (Bool × SInt) :=
    match spec.thetaHiOpt with
    | none => some (false, hiS0)
    | some thU =>
      let thI := DInterval.ofURat thU
      let oneSubTh := DInterval.sub one thI
      if oneSubTh.posGuard then
        let thCap := (DInterval.divPos
          (DInterval.mulNat spec.n (DInterval.mul ⟨vhI.hi, vhI.hi⟩ thI)) oneSubTh).hi
        let hi1 := SInt.min hiS0 thCap
        some (SInt.blt hi1 loS0, hi1)
      else none
  match thRes with
  | none => .fail
  | some (true, _) => .emptyTheta
  | some (false, hiS1) =>
    -- 2. Optional allocation cap (pass 1):
    match applyAllocCapDI spec plI puI alI0 ahI0 loS0 hiS1 with
    | none => .fail
    | some (true, _) => .emptyAlloc
    | some (false, hiS2) =>
      -- 3. Optional `beta` floor & `alpha` contraction:
      match spec.betaOpt with
      | none => .ok loS0 hiS2 alI0 ahI0 alphaI0
      | some (bLo, bHi) =>
        let blI := DInterval.ofSRat bLo
        let bhI := DInterval.ofSRat bHi
        let tmin := DInterval.sub one (DInterval.mulNat 2 ⟨puI.hi, puI.hi⟩)
        let tmax := DInterval.sub one (DInterval.mulNat 2 ⟨plI.lo, plI.lo⟩)
        let bStep1 : Option (Bool × SInt) :=
          if SInt.blt bhI.hi tmin.lo then
            let denB := DInterval.sub (DInterval.add bhI one) (DInterval.mulNat 2 ⟨alI0.lo, alI0.lo⟩)
            if SInt.ble denB.hi SInt.zero then some (true, loS0)
            else if denB.posGuard then
              let numB := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub tmin bhI)
              let lo1 := SInt.max loS0 (DInterval.mulNat spec.n (DInterval.divPos numB denB)).lo
              some (SInt.blt hiS2 lo1, lo1)
            else some (false, loS0)
          else some (false, loS0)
        match bStep1 with
        | none => .fail
        | some (true, _) => .emptyBetaVar
        | some (false, loS1) =>
          let bStep2 : Option (Bool × SInt) :=
            if SInt.blt tmax.hi blI.lo then
              let denB := DInterval.sub (DInterval.sub (DInterval.mulNat 2 ⟨ahI0.hi, ahI0.hi⟩) one) blI
              if SInt.ble denB.hi SInt.zero then some (true, loS1)
              else if denB.posGuard then
                let numB := DInterval.mul ⟨vlI.lo, vlI.lo⟩ (DInterval.sub blI tmax)
                let lo2 := SInt.max loS1 (DInterval.mulNat spec.n (DInterval.divPos numB denB)).lo
                some (SInt.blt hiS2 lo2, lo2)
              else some (false, loS1)
            else some (false, loS1)
          match bStep2 with
          | none => .fail
          | some (true, _) => .emptyBetaVar
          | some (false, loS2) =>
            if SInt.blt SInt.zero loS2 then
              let sCur := DInterval.divNat ⟨loS2, hiS2⟩ spec.n
              let twoSCur := DInterval.mulNat 2 sCur
              if !twoSCur.posGuard then .ok loS2 hiS2 alI0 ahI0 alphaI0
              else
                let vCur : DInterval := ⟨vlI.lo, vhI.hi⟩
                let bCur : DInterval := ⟨blI.lo, bhI.hi⟩
                let poss := DInterval.divPos
                  (DInterval.add
                    (DInterval.sub (DInterval.mul bCur (DInterval.add vCur sCur))
                      (DInterval.mul vCur (DInterval.sub one (DInterval.mulNat 2 pI))))
                    sCur)
                  twoSCur
                let alLoNew := SInt.max alI0.lo poss.lo
                let ahHiNew := SInt.min ahI0.hi poss.hi
                if SInt.blt ahHiNew alLoNew then .emptyBetaAlpha
                else
                  let alINew : DInterval := ⟨alLoNew, SInt.max alLoNew (SInt.min ahHiNew alI0.hi)⟩
                  let ahINew : DInterval := ⟨SInt.min ahHiNew (SInt.max alLoNew ahI0.lo), ahHiNew⟩
                  let alphaINew : DInterval := ⟨alLoNew, ahHiNew⟩
                  match applyAllocCapDI spec plI puI alINew ahINew loS2 hiS2 with
                  | none => .fail
                  | some (true, _) => .emptyAlloc
                  | some (false, hiS3) => .ok loS2 hiS3 alINew ahINew alphaINew
            else
              .ok loS2 hiS2 alI0 ahI0 alphaI0

/-- Verifies a single leaf `b : Box5Shift` at count `k ≤ spec.n` against `spec : FiniteCountSpec`. -/
def checkFiniteLeafDI (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(spec.valid && Nat.ble k spec.n && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let pI := DInterval.hullURat b.pL b.pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let loI0 := DInterval.ofURat b.lamL
    let hiI0 := DInterval.ofURat b.lamU
    let alI0 := DInterval.ofURat b.alL
    let ahI0 := DInterval.ofURat b.alU
    let alphaI0 := DInterval.hullURat b.alL b.alU
    match stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loI0.lo hiI0.hi with
    | .fail => false
    | .emptyTheta =>
      match cert.mode with
      | .emptyThetaVar => true
      | _ => false
    | .emptyBetaVar =>
      match cert.mode with
      | .emptyBetaVar => true
      | _ => false
    | .emptyBetaAlpha =>
      match cert.mode with
      | .emptyBetaAlpha => true
      | _ => false
    | .emptyAlloc =>
      match cert.mode with
      | .emptyAllocVar => true
      | _ => false
    | .ok loS hiS alI ahI alphaI =>
      if !SInt.ble SInt.zero loS || !SInt.ble loS hiS then false
      else
        let loI : DInterval := ⟨loS, SInt.max loS (SInt.min hiS loI0.hi)⟩
        let hiI : DInterval := ⟨SInt.min hiS (SInt.max loS hiI0.lo), hiS⟩
        let lamI : DInterval := ⟨loS, hiS⟩
        let sI := DInterval.divNat lamI spec.n
        let ulI := DInterval.ofSRat uL
        let uhI := DInterval.ofSRat uU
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
                  (DInterval.mulNat spec.n pI)) sr
              let hmHi := (DInterval.ofURat spec.hMinus).hi
              let hpHi := (DInterval.ofURat spec.hPlus).hi
              let hlS := SInt.max hRaw.lo (SInt.negate hmHi)
              let hhS := SInt.min hRaw.hi hpHi
              match cert.mode with
              | .emptyPhase => SInt.blt hhS hlS
              | _ =>
                if !SInt.ble hlS hhS then false
                else
                  match quadraticCapFiniteDI spec.n spec.dCap spec.quads ⟨hlS, hhS⟩ with
                  | none => false
                  | some dCapS =>
                    match cert.mode with
                    | .emptyNegBudget => SInt.blt dCapS SInt.zero
                    | _ =>
                      if !SInt.ble SInt.zero dCapS then false
                      else
                        checkFiniteLeafStage3DI spec k b cert
                          plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI
                          srLo srHi dCapS
        | _, _ => false

/-- Recursively verifies `tree : FiniteCountTree` on `curBox : Box5Shift` at count `k`. -/
def checkFiniteTreeAux (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) :
    FiniteCountTree → Bool
  | .leaf cert =>
    forceCountBool (checkFiniteLeafDI spec k curBox cert) id
  | .split axis left right =>
    match splitBox5ShiftMid curBox axis with
    | none => false
    | some (lBox, rBox) =>
      forceCountBool (checkFiniteTreeAux spec k lBox left) fun okL =>
        if okL then checkFiniteTreeAux spec k rBox right else false

/-- Verifies a list of `n + 1` root count trees (`k = 0, 1, ..., n`) starting at index `k`. -/
def checkFiniteRootsAux (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    Nat → List FiniteCountTree → Bool
  | k, [] => Nat.beq k (Nat.add spec.n 1)
  | k, t :: ts =>
    if Nat.ble k spec.n then
      forceCountBool (checkFiniteTreeAux spec k rootBox t) fun ok =>
        if ok then checkFiniteRootsAux spec rootBox (Nat.add k 1) ts else false
    else false

/-- Top-level pure `Bool` verifier for a complete `(n + 1)`-root `FiniteCountTree` forest. -/
def checkFiniteCountForest (spec : FiniteCountSpec) (roots : List FiniteCountTree) : Bool :=
  spec.valid &&
  Nat.beq roots.length (Nat.add spec.n 1) &&
  checkFiniteRootsAux spec spec.rootBoxShift 0 roots

end BerryEsseen
