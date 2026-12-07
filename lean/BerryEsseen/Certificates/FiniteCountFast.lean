module

public import BerryEsseen.Certificates.FiniteCountDefs

/-!
# Strict C++ Kernel-Fast Evaluator for `checkFiniteCountForest`

Provides `FiniteCountFast.checkFiniteCountForestFast`, an execution-equivalent mirror of
`checkFiniteCountForest` that eagerly collapses intermediate `Nat`, `URat`, `SInt`, and
`DInterval` values to flat `LitVal::Nat` constructors via `forceCountNat`, `forceCountSInt`,
and `forceCountDI` at every tree split, binary-exponentiation step, square-root bracket,
Gaussian series step, binomial sum, incoming MGF loop, and leaf stage boundary.

Proves exact boolean equality (`checkFiniteCountForestFast_eq`) and the strict
`< esseenConstant` wrapper (`checkFiniteCountForestFast_lt_esseenConstant`).
-/

@[expose] public section

namespace BerryEsseen.FiniteCountFast

/-- Strict `URat` evaluator collapsing `num` and `den` to flat `LitVal::Nat` literals. -/
def forceURat {α : Type} (q : URat) (f : URat → α) : α :=
  forceCountNat q.num fun nm =>
    forceCountNat q.den fun dn =>
      f ⟨nm, dn⟩

private theorem forceURat_eq {α : Type} (q : URat) (f : URat → α) :
    forceURat q f = f q := by
  rcases q with ⟨nm, dn⟩
  simp [forceURat]

/-- Strict `Option SInt` evaluator. -/
def forceOptSInt (o : Option SInt) : Option SInt :=
  match o with
  | none => none
  | some s => forceCountSInt s some

theorem forceOptSInt_eq (o : Option SInt) :
    forceOptSInt o = o := by
  cases o <;> simp [forceOptSInt]

/-- Strict `Option DInterval` evaluator. -/
def forceOptDI (o : Option DInterval) : Option DInterval :=
  match o with
  | none => none
  | some d => forceCountDI d some

private theorem forceOptDI_eq (o : Option DInterval) :
    forceOptDI o = o := by
  cases o <;> simp [forceOptDI]

/-- CPS `Option DInterval` materializer. -/
def forceOptDICPS {β : Type} (o : Option DInterval) (k : Option DInterval → β) : β :=
  match o with
  | none => k none
  | some d => forceCountDI d fun dF => k (some dF)

theorem forceOptDICPS_eq {β : Type} (o : Option DInterval) (k : Option DInterval → β) :
    forceOptDICPS o k = k o := by
  cases o <;> simp [forceOptDICPS]

/-- CPS list materializer collapsing the entire list spine and every element to literal constructors. -/
def forceListCPS {α β : Type} (forceElem : α → (α → β) → β) :
    List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k =>
    forceElem x fun xF =>
      forceListCPS forceElem xs fun xsF =>
        k (xF :: xsF)

private theorem forceListCPS_eq {α β : Type} (forceElem : α → (α → β) → β)
    (hElem : ∀ (x : α) (g : α → β), forceElem x g = g x) :
    ∀ (xs : List α) (k : List α → β), forceListCPS forceElem xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by
    unfold forceListCPS
    rw [hElem, forceListCPS_eq forceElem hElem xs]

def forceMassPairCPS {β : Type} (p : SInt × SInt) (k : (SInt × SInt) → β) : β :=
  forceCountSInt p.1 fun a =>
    forceCountSInt p.2 fun b =>
      k (a, b)

private theorem forceMassPairCPS_eq {β : Type} (p : SInt × SInt) (k : (SInt × SInt) → β) :
    forceMassPairCPS p k = k p := by
  rcases p with ⟨a, b⟩
  simp [forceMassPairCPS]

def forcePlaneCPS {β : Type} (p : DInterval × DInterval × DInterval)
    (k : (DInterval × DInterval × DInterval) → β) : β :=
  forceCountDI p.1 fun a =>
    forceCountDI p.2.1 fun b =>
      forceCountDI p.2.2 fun c =>
        k (a, b, c)

private theorem forcePlaneCPS_eq {β : Type} (p : DInterval × DInterval × DInterval)
    (k : (DInterval × DInterval × DInterval) → β) :
    forcePlaneCPS p k = k p := by
  rcases p with ⟨a, b, c⟩
  simp [forcePlaneCPS]

def forceCoeffs5SIntCPS {β : Type} (c : Coeffs5SInt) (k : Coeffs5SInt → β) : β :=
  forceCountSInt c.b0 fun b0 =>
    forceCountSInt c.b1 fun b1 =>
      forceCountSInt c.b2 fun b2 =>
        forceCountSInt c.b3 fun b3 =>
          forceCountSInt c.b4 fun b4 =>
            k ⟨b0, b1, b2, b3, b4⟩

private theorem forceCoeffs5SIntCPS_eq {β : Type} (c : Coeffs5SInt) (k : Coeffs5SInt → β) :
    forceCoeffs5SIntCPS c k = k c := by
  rcases c with ⟨b0, b1, b2, b3, b4⟩
  simp [forceCoeffs5SIntCPS]

/-- Strict `O(log n)` interval power forcing each squaring and odd product to flat literals. -/
def fastPowDIAux (fuel : Nat) (a : DInterval) (n : Nat) : DInterval :=
  match fuel with
  | 0 => DInterval.ofNat 1
  | fuel' + 1 =>
    if Nat.beq n 0 then DInterval.ofNat 1
    else if Nat.beq n 1 then a
    else
      forceCountDI (DInterval.sq a) fun a2 =>
        forceCountDI (fastPowDIAux fuel' a2 (Nat.div n 2)) fun half =>
          if Nat.beq (Nat.mod n 2) 0 then half
          else forceCountDI (DInterval.mul half a) id

private theorem fastPowDIAux_eq (fuel : Nat) (a : DInterval) (n : Nat) :
    fastPowDIAux fuel a n = DInterval.powAux fuel a n := by
  induction fuel generalizing a n with
  | zero => rfl
  | succ fuel' ih =>
    unfold fastPowDIAux DInterval.powAux
    simp [ih]

def fastPowDI (a : DInterval) (n : Nat) : DInterval :=
  forceCountDI a fun aF => fastPowDIAux n aF n

theorem fastPowDI_eq (a : DInterval) (n : Nat) :
    fastPowDI a n = DInterval.pow a n := by
  simp [fastPowDI, DInterval.pow, fastPowDIAux_eq]

/-- Strict `(a0^m0 * a1^m1).hi` forcing both binary powers to flat literals. -/
def mulPowHiFast (a0 : DInterval) (m0 : Nat) (a1 : DInterval) (m1 : Nat) : SInt :=
  forceCountDI (fastPowDI a0 m0) fun p0 =>
    forceCountDI (fastPowDI a1 m1) fun p1 =>
      forceCountSInt (DInterval.mul p0 p1).hi id

private theorem mulPowHiFast_eq (a0 : DInterval) (m0 : Nat) (a1 : DInterval) (m1 : Nat) :
    mulPowHiFast a0 m0 a1 m1 = (DInterval.mul (DInterval.pow a0 m0) (DInterval.pow a1 m1)).hi := by
  simp only [mulPowHiFast, forceCountDI_eq, forceCountSInt_eq, id_eq, fastPowDI_eq]

/-- Strict `O(j)` binomial coefficient collapsing intermediate `Nat` products/quotients. -/
def fastChooseF : Nat → Nat → Nat
  | _, 0 => 1
  | n, j + 1 =>
    forceCountNat (fastChooseF n j) fun prev =>
      forceCountNat (Nat.div (Nat.mul prev (Nat.sub n j)) (Nat.add j 1)) id

private theorem fastChooseF_eq (n : Nat) : ∀ j : Nat, fastChooseF n j = fastChoose n j
  | 0 => rfl
  | j + 1 => by
    unfold fastChooseF fastChoose
    simp [fastChooseF_eq n j]

/-- Strict `isqrt` helpers eliminating `2^12` call-by-name Newton blowups in kernel WHNF. -/
def isqrtCoarseAuxF (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.ble (Nat.mul s s) n then
      forceCountNat (Nat.mul s 65536) fun sNext =>
        isqrtCoarseAuxF fuel' n sNext
    else s

private theorem isqrtCoarseAuxF_eq (fuel : Nat) (n : Nat) :
    ∀ s : Nat, isqrtCoarseAuxF fuel n s = isqrtCoarseAux fuel n s := by
  induction fuel with
  | zero => intro _; rfl
  | succ fuel' ih =>
    intro s
    unfold isqrtCoarseAuxF isqrtCoarseAux
    simp only [forceCountNat_eq, ih]

def isqrtMidAuxF (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    forceCountNat (Nat.div s 16) fun s1 =>
      if Nat.ble n (Nat.mul s1 s1) then
        isqrtMidAuxF fuel' n s1
      else s

private theorem isqrtMidAuxF_eq (fuel : Nat) (n : Nat) :
    ∀ s : Nat, isqrtMidAuxF fuel n s = isqrtMidAux fuel n s := by
  induction fuel with
  | zero => intro _; rfl
  | succ fuel' ih =>
    intro s
    unfold isqrtMidAuxF isqrtMidAux
    simp only [forceCountNat_eq, ih]

def isqrtNewtonAuxF (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.beq s 0 then 0
    else
      forceCountNat (Nat.div (Nat.add s (Nat.div n s)) 2) fun s1 =>
        if Nat.ble s s1 then s
        else isqrtNewtonAuxF fuel' n s1

private theorem isqrtNewtonAuxF_eq (fuel : Nat) (n : Nat) :
    ∀ s : Nat, isqrtNewtonAuxF fuel n s = isqrtNewtonAux fuel n s := by
  induction fuel with
  | zero => intro _; rfl
  | succ fuel' ih =>
    intro s
    unfold isqrtNewtonAuxF isqrtNewtonAux
    simp only [forceCountNat_eq, ih]

def isqrtNatF (n : Nat) : Nat :=
  forceCountNat n fun nF =>
    if Nat.beq nF 0 then 0
    else
      forceCountNat (scaleFloor nF) fun q =>
        let s2Raw :=
          if Nat.ble 144115188075855872 q && Nat.ble q 4611686018427387903 then
            isqrtNewtonAuxF 10 nF 2305843009213693952
          else
            forceCountNat (isqrtCoarseAuxF 8 nF 1) fun s0 =>
              forceCountNat (isqrtMidAuxF 4 nF s0) fun s1 =>
                isqrtNewtonAuxF 12 nF s1
        forceCountNat s2Raw fun s2 =>
          if Nat.ble (Nat.mul s2 s2) nF then
            s2
          else
            forceCountNat (Nat.sub s2 1) id

private theorem isqrtNatF_eq (n : Nat) : isqrtNatF n = isqrtNat n := by
  unfold isqrtNatF isqrtNat
  simp only [forceCountNat_eq, id_eq, isqrtNewtonAuxF_eq, isqrtCoarseAuxF_eq, isqrtMidAuxF_eq]

/-- Strict `sqrtChecked` evaluating `isqrtNatF` in `O(12)` flat GMP divisions instead of `2^12`. -/
def sqrtCheckedF (a : DInterval) : Option DInterval :=
  forceCountDI a fun aF =>
    if aF.nonnegGuard && SInt.ble SInt.zero aF.hi then
      forceCountNat (Nat.mul prawitzGridScale aF.lo.mag) fun nlo =>
        forceCountNat (Nat.mul prawitzGridScale aF.hi.mag) fun nhi =>
          forceCountNat (isqrtNatF nlo) fun slo =>
            forceCountNat (Nat.add slo 1) fun slo1 =>
              let shiRaw :=
                if Nat.beq nlo nhi then
                  if Nat.beq (Nat.mul slo slo) nlo then slo else slo1
                else if Nat.ble nhi (Nat.mul slo1 slo1) then
                  slo1
                else
                  let rhiRaw :=
                    if !Nat.beq slo 0 && Nat.ble aF.hi.mag (Nat.mul 4 aF.lo.mag) then
                      forceCountNat (Nat.div (Nat.add slo (Nat.div nhi slo)) 2) fun s0 =>
                        forceCountNat (isqrtNewtonAuxF 6 nhi (Nat.add s0 1)) fun s2 =>
                          if Nat.ble (Nat.mul s2 s2) nhi then s2 else Nat.sub s2 1
                    else
                      isqrtNatF nhi
                  forceCountNat rhiRaw fun rhi =>
                    if Nat.beq (Nat.mul rhi rhi) nhi then rhi else Nat.add rhi 1
              forceCountNat shiRaw fun shi =>
                if Nat.ble (Nat.mul slo slo) nlo && Nat.ble nhi (Nat.mul shi shi) then
                  some ⟨⟨false, slo⟩, ⟨false, shi⟩⟩
                else none
    else none

theorem sqrtCheckedF_eq (a : DInterval) :
    sqrtCheckedF a = DInterval.sqrtChecked a := by
  unfold sqrtCheckedF DInterval.sqrtChecked
  simp only [forceCountDI_eq, forceCountNat_eq, isqrtNatF_eq, isqrtNewtonAuxF_eq]

/-- Strict Gaussian series loop collapsing `acc`, `uPow`, and `d2kFact` at every step. -/
def gaussHalfIntLoopF (u2 : DInterval) (rem k : Nat)
    (uPow : DInterval) (d2kFact : Nat) (acc : DInterval) : DInterval × DInterval × Nat :=
  match rem with
  | 0 => (acc, uPow, d2kFact)
  | rem' + 1 =>
    forceCountNat (Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1)) fun denom =>
      let t := DInterval.divNat uPow denom
      let term := if Nat.beq (Nat.mod k 2) 0 then t else DInterval.neg t
      forceCountDI (DInterval.add acc term) fun acc' =>
        forceCountDI (DInterval.mul uPow u2) fun uPow' =>
          forceCountNat (Nat.mul d2kFact (Nat.mul 2 (Nat.add k 1))) fun d2kFact' =>
            forceCountNat (Nat.add k 1) fun k' =>
              gaussHalfIntLoopF u2 rem' k' uPow' d2kFact' acc'

private theorem gaussHalfIntLoopF_eq (u2 : DInterval) (rem : Nat) :
    ∀ (k : Nat) (uPow : DInterval) (d2kFact : Nat) (acc : DInterval),
      gaussHalfIntLoopF u2 rem k uPow d2kFact acc =
        gaussHalfIntLoop u2 rem k uPow d2kFact acc := by
  induction rem with
  | zero => intros; rfl
  | succ rem' ih =>
    intros k uPow d2kFact acc
    unfold gaussHalfIntLoopF gaussHalfIntLoop
    simp [ih]

/-- Strict `expNegLoopAux` collapsing `acc`, `sPow`, and `fact` at every Taylor term. -/
def expNegLoopAuxF (sI : DInterval) (rem k : Nat)
    (sPow : DInterval) (fact : Nat) (acc : DInterval) : DInterval :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let p := DInterval.divNat sPow fact
    let term := if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p
    forceCountDI (DInterval.add acc term) fun acc' =>
      if Nat.beq rem' 0 then
        acc'
      else
        forceCountDI (DInterval.mul sPow sI) fun sPow' =>
          forceCountNat (Nat.mul fact (Nat.add k 1)) fun fact' =>
            forceCountNat (Nat.add k 1) fun k' =>
              expNegLoopAuxF sI rem' k' sPow' fact' acc'

private theorem expNegLoopAuxF_eq (sI : DInterval) (rem : Nat) :
    ∀ (k : Nat) (sPow : DInterval) (fact : Nat) (acc : DInterval),
      expNegLoopAuxF sI rem k sPow fact acc =
        DInterval.expNegLoopAux sI rem k sPow fact acc := by
  induction rem with
  | zero => intros; rfl
  | succ rem' ih =>
    intros k sPow fact acc
    unfold expNegLoopAuxF DInterval.expNegLoopAux
    simp only [forceCountDI_eq, forceCountNat_eq, ih]

def expNegUnitCheckedF (x : DInterval) : Option DInterval :=
  forceCountDI x fun xF =>
    let oneHi := (DInterval.ofNat 1).hi
    if xF.nonnegGuard && SInt.ble xF.hi oneHi then
      forceCountSInt (SInt.maxZero xF.hi) fun hiClean =>
        forceCountSInt (SInt.maxZero xF.lo) fun loClean =>
          let steps :=
            if Nat.ble (Nat.mul 64 hiClean.mag) prawitzGridScale then 8
            else if Nat.ble (Nat.mul 16 hiClean.mag) prawitzGridScale then 10
            else if Nat.ble (Nat.mul 4 hiClean.mag) prawitzGridScale then 14
            else 20
          let hiPt : DInterval := ⟨hiClean, hiClean⟩
          let loPt : DInterval := ⟨loClean, loClean⟩
          forceCountDI (expNegLoopAuxF hiPt steps 0 (DInterval.ofNat 1) 1 DInterval.zero) fun eHi =>
            let eLoRaw :=
              if Nat.beq loClean.mag hiClean.mag then eHi
              else expNegLoopAuxF loPt steps 0 (DInterval.ofNat 1) 1 DInterval.zero
            forceCountDI eLoRaw fun eLo =>
              let lo := SInt.maxZero (SInt.sub eHi.lo ⟨false, 1⟩)
              let hi := SInt.min (SInt.add eLo.hi ⟨false, 1⟩) oneHi
              forceOptDI (some ⟨lo, hi⟩)
    else none

private theorem expNegUnitCheckedF_eq (x : DInterval) :
    expNegUnitCheckedF x = DInterval.expNegUnitChecked x := by
  unfold expNegUnitCheckedF DInterval.expNegUnitChecked
  simp only [forceCountDI_eq, forceCountSInt_eq, expNegLoopAuxF_eq, forceOptDI_eq]

def expNeg64CheckedF (uI : DInterval) : Option DInterval :=
  forceCountDI uI fun uF =>
    match expNegUnitCheckedF (DInterval.divNat uF 64) with
    | none => none
    | some e0 =>
      forceCountDI (DInterval.sq e0) fun e1 =>
        forceCountDI (DInterval.sq e1) fun e2 =>
          forceCountDI (DInterval.sq e2) fun e3 =>
            forceCountDI (DInterval.sq e3) fun e4 =>
              forceCountDI (DInterval.sq e4) fun e5 =>
                forceCountDI (DInterval.sq e5) some

private theorem expNeg64CheckedF_eq (uI : DInterval) :
    expNeg64CheckedF uI = expNeg64Checked uI := by
  unfold expNeg64CheckedF expNeg64Checked DInterval.letForce
  simp only [forceCountDI_eq, expNegUnitCheckedF_eq]
  convert rfl

def expPos64CheckedF (uI : DInterval) : Option DInterval :=
  forceCountDI uI fun uF =>
    match expNegUnitCheckedF (DInterval.divNat uF 64) with
    | none => none
    | some eNeg =>
      if eNeg.posGuard then
        forceCountDI (DInterval.invPos eNeg) fun inv0 =>
          forceCountDI (DInterval.sq inv0) fun e1 =>
            forceCountDI (DInterval.sq e1) fun e2 =>
              forceCountDI (DInterval.sq e2) fun e3 =>
                forceCountDI (DInterval.sq e3) fun e4 =>
                  forceCountDI (DInterval.sq e4) fun e5 =>
                    forceCountDI (DInterval.sq e5) some
      else none

private theorem expPos64CheckedF_eq (uI : DInterval) :
    expPos64CheckedF uI = expPos64Checked uI := by
  unfold expPos64CheckedF expPos64Checked
  simp only [forceCountDI_eq, expNegUnitCheckedF_eq]
  convert rfl

def expNegNonnegCheckedF (uI : DInterval) : Option DInterval :=
  forceCountDI uI fun uF =>
    if !(uF.nonnegGuard && SInt.ble uF.lo uF.hi) then none
    else
      let cap64 := (DInterval.ofNat 64).lo
      if SInt.ble uF.hi cap64 then
        expNeg64CheckedF uF
      else
        forceCountSInt (SInt.min uF.lo cap64) fun mLo =>
          match expNeg64CheckedF ⟨mLo, mLo⟩ with
          | none => none
          | some eHi => forceOptDI (some ⟨SInt.zero, eHi.hi⟩)

theorem expNegNonnegCheckedF_eq (uI : DInterval) :
    expNegNonnegCheckedF uI = expNegNonnegChecked uI := by
  unfold expNegNonnegCheckedF expNegNonnegChecked
  simp only [forceCountDI_eq, forceCountSInt_eq, expNeg64CheckedF_eq, forceOptDI_eq]
  convert rfl

def expHiAnyCheckedF (xI : DInterval) : Option SInt :=
  forceCountDI xI fun xF =>
    let hiPt : DInterval := ⟨xF.hi, xF.hi⟩
    if SInt.ble SInt.zero xF.hi then
      match expPos64CheckedF hiPt with
      | none => none
      | some e => some e.hi
    else
      let negPt : DInterval := ⟨SInt.negate xF.hi, SInt.negate xF.hi⟩
      match expNegNonnegCheckedF negPt with
      | none => none
      | some e => some e.hi

private theorem expHiAnyCheckedF_eq (xI : DInterval) :
    expHiAnyCheckedF xI = expHiAnyChecked xI := by
  unfold expHiAnyCheckedF expHiAnyChecked
  simp only [forceCountDI_eq, expPos64CheckedF_eq, expNegNonnegCheckedF_eq]
  convert rfl

def gaussPDFNonnegCheckedF (phi0F : DInterval) (uI : DInterval) : Option DInterval :=
  forceCountDI uI fun uF =>
    match expNegNonnegCheckedF (DInterval.divNat (DInterval.sq uF) 2) with
    | none => none
    | some e => forceCountDI (DInterval.mul phi0F e) some

private theorem gaussPDFNonnegCheckedF_eq (uI : DInterval) :
    gaussPDFNonnegCheckedF phi0DI uI = gaussPDFNonnegChecked uI := by
  unfold gaussPDFNonnegCheckedF gaussPDFNonnegChecked
  simp only [forceCountDI_eq, expNegNonnegCheckedF_eq]
  convert rfl

def gaussCDFNonnegAnyCheckedF (phi0F : DInterval) (uI : DInterval) : Option DInterval :=
  forceCountDI uI fun uF =>
    if uF.nonnegGuard && SInt.ble SInt.zero uF.hi then
      let halfDI := DInterval.ofURat ⟨1, 2⟩
      let oneDI := DInterval.ofNat 1
      let sevenHalvesHi := (DInterval.ofURat ⟨7, 2⟩).hi
      if SInt.ble uF.hi sevenHalvesHi then
        forceCountNat (gaussHalfIntOrder uF.hi) fun m =>
          forceCountDI (DInterval.sq uF) fun u2 =>
            let (loInt, uPow2m, d2m) :=
              gaussHalfIntLoopF u2 (Nat.mul 2 m) 0 uF 1 DInterval.zero
            let loPos : DInterval := ⟨SInt.maxZero loInt.lo, SInt.maxZero loInt.hi⟩
            let hiInt :=
              DInterval.add loInt (DInterval.divNat uPow2m (Nat.mul d2m (Nat.add (Nat.mul 4 m) 1)))
            let loCDF := (DInterval.add halfDI (DInterval.mul phi0F loPos)).lo
            let hiCDF := SInt.min oneDI.hi (DInterval.add halfDI (DInterval.mul phi0F hiInt)).hi
            forceOptDI (some ⟨loCDF, hiCDF⟩)
      else if uF.posGuard then
        let uLoPt : DInterval := ⟨uF.lo, uF.lo⟩
        match gaussPDFNonnegCheckedF phi0F uLoPt with
        | none => none
        | some pdfLo =>
          let tail := DInterval.divPos pdfLo uLoPt
          forceOptDI (some ⟨(DInterval.sub oneDI tail).lo, oneDI.hi⟩)
      else none
    else none

private theorem gaussCDFNonnegAnyCheckedF_eq (uI : DInterval) :
    gaussCDFNonnegAnyCheckedF phi0DI uI = gaussCDFNonnegAnyChecked uI := by
  unfold gaussCDFNonnegAnyCheckedF gaussCDFNonnegAnyChecked
  simp only [forceCountDI_eq, forceCountNat_eq, gaussHalfIntLoopF_eq,
    gaussPDFNonnegCheckedF_eq, forceOptDI_eq]
  convert rfl

def normalLowerAnyDIF (phi0F : DInterval) (numI denI : DInterval) : Option SInt :=
  forceCountDI numI fun numF =>
    forceCountDI denI fun denF =>
      match sqrtCheckedF denF with
      | none => none
      | some sr =>
        if sr.posGuard then
          if SInt.ble SInt.zero numF.lo then
            let srHiPt : DInterval := ⟨sr.hi, sr.hi⟩
            if srHiPt.posGuard then
              forceCountDI (DInterval.divPos ⟨numF.lo, numF.lo⟩ srHiPt) fun u =>
                let uLo := SInt.maxZero u.lo
                match gaussCDFNonnegAnyCheckedF phi0F ⟨uLo, uLo⟩ with
                | none => none
                | some c => forceOptSInt (some c.lo)
            else none
          else
            let negLo := SInt.negate numF.lo
            forceCountDI (DInterval.divPos ⟨negLo, negLo⟩ ⟨sr.lo, sr.lo⟩) fun u =>
              match gaussCDFNonnegAnyCheckedF phi0F ⟨u.hi, u.hi⟩ with
              | none => none
              | some c => forceOptSInt (some (DInterval.sub (DInterval.ofNat 1) c).lo)
        else none

theorem normalLowerAnyDIF_eq (numI denI : DInterval) :
    normalLowerAnyDIF phi0DI numI denI = normalLowerAnyDI numI denI := by
  unfold normalLowerAnyDIF normalLowerAnyDI
  simp only [forceCountDI_eq, sqrtCheckedF_eq, gaussCDFNonnegAnyCheckedF_eq, forceOptSInt_eq]
  convert rfl

/-- Strict common-denominator midpoint bisection collapsing every `URat` numerator and denominator. -/
def splitURatMidCommonF (lo hi : URat) : (URat × URat) × (URat × URat) :=
  forceURat lo fun loF =>
    forceURat hi fun hiF =>
      forceCountNat (Nat.add loF.num hiF.num) fun s =>
        let d := loF.den
        if Nat.beq (Nat.mod s 2) 0 then
          forceCountNat (Nat.div s 2) fun mNum =>
            let m : URat := ⟨mNum, d⟩
            ((loF, m), (m, hiF))
        else
          forceCountNat (Nat.mul 2 d) fun d2 =>
            forceCountNat (Nat.mul 2 loF.num) fun lNum =>
              forceCountNat (Nat.mul 2 hiF.num) fun rNum =>
                let m : URat := ⟨s, d2⟩
                ((⟨lNum, d2⟩, m), (m, ⟨rNum, d2⟩))

private theorem splitURatMidCommonF_eq (lo hi : URat) :
    splitURatMidCommonF lo hi = splitURatMidCommon lo hi := by
  unfold splitURatMidCommonF splitURatMidCommon
  simp only [forceURat_eq, forceCountNat_eq]

def splitBox5ShiftMidF (b : Box5Shift) (axis : Nat) : Option (Box5Shift × Box5Shift) :=
  match axis with
  | 0 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommonF b.pL b.pU
    some ({ b with pL := l0, pU := m0 }, { b with pL := m1, pU := r1 })
  | 1 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommonF b.lamL b.lamU
    some ({ b with lamL := l0, lamU := m0 }, { b with lamL := m1, lamU := r1 })
  | 2 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommonF b.alL b.alU
    some ({ b with alL := l0, alU := m0 }, { b with alL := m1, alU := r1 })
  | 3 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommonF b.uShiftL b.uShiftU
    some ({ b with uShiftL := l0, uShiftU := m0 }, { b with uShiftL := m1, uShiftU := r1 })
  | 4 =>
    let ((l0, m0), (m1, r1)) := splitURatMidCommonF b.a0L b.a0U
    some ({ b with a0L := l0, a0U := m0 }, { b with a0L := m1, a0U := r1 })
  | _ => none

theorem splitBox5ShiftMidF_eq (b : Box5Shift) (axis : Nat) :
    splitBox5ShiftMidF b axis = splitBox5ShiftMid b axis := by
  unfold splitBox5ShiftMidF splitBox5ShiftMid
  cases axis with
  | zero => simp [splitURatMidCommonF_eq]
  | succ a1 =>
    cases a1 with
    | zero => simp [splitURatMidCommonF_eq]
    | succ a2 =>
      cases a2 with
      | zero => simp [splitURatMidCommonF_eq]
      | succ a3 =>
        cases a3 with
        | zero => simp [splitURatMidCommonF_eq]
        | succ a4 =>
          cases a4 with
          | zero => simp [splitURatMidCommonF_eq]
          | succ _ => rfl

/-- Strict binomial term using `fastChooseF` and `fastPowDI`. -/
def binomNTermDIF (n : Nat) (pI : DInterval) (j : Nat) : DInterval :=
  forceCountDI pI fun pF =>
    forceCountNat (fastChooseF n j) fun ch =>
      forceCountDI (DInterval.sub (DInterval.ofNat 1) pF) fun qF =>
        forceCountDI (fastPowDI pF j) fun pj =>
          forceCountDI (fastPowDI qF (Nat.sub n j)) fun qnj =>
            forceCountDI (DInterval.mulNat ch (DInterval.mul pj qnj)) id

private theorem binomNTermDIF_eq (n : Nat) (pI : DInterval) (j : Nat) :
    binomNTermDIF n pI j = binomNTermDI n pI j := by
  unfold binomNTermDIF binomNTermDI
  simp [fastChooseF_eq, fastPowDI_eq]

def binomNMassBoundsDIF (n : Nat) (pl pu : URat) (j : Nat) : SInt × SInt :=
  forceCountDI (binomNTermDIF n (DInterval.ofURat pl) j) fun va =>
    forceCountDI (binomNTermDIF n (DInterval.ofURat pu) j) fun vb =>
      forceCountSInt (SInt.min va.lo vb.lo) fun lo =>
        forceCountSInt (SInt.max va.hi vb.hi) fun hi0 =>
          let mode : URat := ⟨j, n⟩
          if URat.leVal pl mode && URat.leVal mode pu then
            forceCountSInt (SInt.max hi0 (binomNTermDIF n (DInterval.ofURat mode) j).hi) fun hi =>
              (lo, hi)
          else (lo, hi0)

private theorem binomNMassBoundsDIF_eq (n : Nat) (pl pu : URat) (j : Nat) :
    binomNMassBoundsDIF n pl pu j = binomNMassBoundsDI n pl pu j := by
  unfold binomNMassBoundsDIF binomNMassBoundsDI
  simp only [forceCountDI_eq, forceCountSInt_eq, binomNTermDIF_eq]
  split_ifs <;> rfl

def binomNCumHiAuxF (n : Nat) (plI : DInterval) : Nat → SInt
  | 0 => SInt.zero
  | r + 1 =>
    forceCountSInt (binomNCumHiAuxF n plI r) fun acc =>
      forceCountSInt (SInt.add acc (binomNTermDIF n plI r).hi) id

private theorem binomNCumHiAuxF_eq (n : Nat) (plI : DInterval) :
    ∀ r : Nat, binomNCumHiAuxF n plI r = binomNCumHiAux n plI r
  | 0 => rfl
  | r + 1 => by
    unfold binomNCumHiAuxF binomNCumHiAux
    simp [binomNCumHiAuxF_eq n plI r, binomNTermDIF_eq]

def binomNCdfMidAuxF (n : Nat) (pmI : DInterval) : Nat → DInterval
  | 0 => DInterval.zero
  | r + 1 =>
    forceCountDI (binomNCdfMidAuxF n pmI r) fun acc =>
      forceCountDI (DInterval.add acc (binomNTermDIF n pmI r)) id

private theorem binomNCdfMidAuxF_eq (n : Nat) (pmI : DInterval) :
    ∀ r : Nat, binomNCdfMidAuxF n pmI r = binomNCdfMidAux n pmI r
  | 0 => rfl
  | r + 1 => by
    unfold binomNCdfMidAuxF binomNCdfMidAux
    simp [binomNCdfMidAuxF_eq n pmI r, binomNTermDIF_eq]

/-- Pre-evaluated `exp(-m)` table for integer exponents `m = start .. start + rem - 1`. -/
def buildExpNegNatTbl : Nat → Nat → List (Option DInterval)
  | 0, _ => []
  | rem + 1, m =>
    let v := expNegNonnegCheckedF (DInterval.ofNat m)
    v :: buildExpNegNatTbl rem (forceCountNat (Nat.add m 1) id)

def lookupOptDI : List (Option DInterval) → Nat → Option (Option DInterval)
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, i + 1 => lookupOptDI vs i

def evalExpNegOfNatCached (tbl : List (Option DInterval)) (m : Nat) : Option DInterval :=
  match lookupOptDI tbl m with
  | some res => res
  | none => expNegNonnegCheckedF (DInterval.ofNat m)

def ExpNegTblValid (tbl : List (Option DInterval)) : Prop :=
  ∀ (m : Nat) (res : Option DInterval),
    lookupOptDI tbl m = some res → res = expNegNonnegChecked (DInterval.ofNat m)

private theorem lookup_buildExpNegNatTbl (len : Nat) :
    ∀ (start i : Nat) (res : Option DInterval),
      lookupOptDI (buildExpNegNatTbl len start) i = some res →
      res = expNegNonnegChecked (DInterval.ofNat (start + i)) := by
  induction len with
  | zero => intro _ _ _ h; cases h
  | succ rem ih =>
    intro start i res h
    cases i with
    | zero =>
      simp only [buildExpNegNatTbl, lookupOptDI, Option.some.injEq] at h
      rw [← h, Nat.add_zero, expNegNonnegCheckedF_eq]
    | succ i' =>
      simp only [buildExpNegNatTbl, lookupOptDI, forceCountNat_eq, id_eq] at h
      have := ih (Nat.add start 1) i' res h
      rwa [show Nat.add start 1 + i' = start + (i' + 1) by change (start + 1) + i' = _; omega] at this

private theorem buildExpNegNatTbl_valid (len : Nat) :
    ExpNegTblValid (buildExpNegNatTbl len 0) := by
  intro m res h
  simpa only [Nat.zero_add] using lookup_buildExpNegNatTbl len 0 m res h

private theorem evalExpNegOfNatCached_eq {tbl : List (Option DInterval)}
    (htbl : ExpNegTblValid tbl) (m : Nat) :
    evalExpNegOfNatCached tbl m = expNegNonnegChecked (DInterval.ofNat m) := by
  unfold evalExpNegOfNatCached
  cases h : lookupOptDI tbl m with
  | none => exact expNegNonnegCheckedF_eq _
  | some res => exact htbl m res h

/-- Cached binomial mass, cumulative upper, and midpoint CDF arrays for a fixed `(n, pL, pU)` slab. -/
structure ProbSlabCache where
  n : Nat
  pL : URat
  pU : URat
  massTbl : List (SInt × SInt)
  cumHiTbl : List SInt
  cdfMidTbl : List DInterval

def buildMassBoundsTbl (n : Nat) (pl pu : URat) : Nat → Nat → List (SInt × SInt)
  | 0, _ => []
  | rem + 1, j =>
    let pair := binomNMassBoundsDIF n pl pu j
    pair :: buildMassBoundsTbl n pl pu rem (forceCountNat (Nat.add j 1) id)

def buildCumHiTbl (n : Nat) (plI : DInterval) : Nat → Nat → SInt → List SInt
  | 0, _, _ => []
  | rem + 1, r, acc =>
    forceCountSInt (SInt.add acc (binomNTermDIF n plI r).hi) fun acc' =>
      acc' :: buildCumHiTbl n plI rem (forceCountNat (Nat.add r 1) id) acc'

def buildCdfMidTbl (n : Nat) (pmI : DInterval) : Nat → Nat → DInterval → List DInterval
  | 0, _, _ => []
  | rem + 1, r, acc =>
    forceCountDI (DInterval.add acc (binomNTermDIF n pmI r)) fun acc' =>
      acc' :: buildCdfMidTbl n pmI rem (forceCountNat (Nat.add r 1) id) acc'

def buildProbSlabCache (n : Nat) (pL pU : URat) : ProbSlabCache :=
  forceURat pL fun plF =>
    forceURat pU fun puF =>
      forceCountDI (DInterval.ofURat plF) fun plI =>
        forceCountDI (DInterval.ofURat puF) fun puI =>
          forceCountDI (DInterval.divNat (DInterval.add plI puI) 2) fun pmI =>
            let len := forceCountNat (Nat.add n 1) id
            { n := n
            , pL := plF
            , pU := puF
            , massTbl := buildMassBoundsTbl n plF puF len 0
            , cumHiTbl := buildCumHiTbl n plI len 0 SInt.zero
            , cdfMidTbl := buildCdfMidTbl n pmI len 0 DInterval.zero }

def lookupListElem {α : Type} : List α → Nat → Option α
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, i + 1 => lookupListElem vs i

def ProbSlabCache.matchesSlab (c : ProbSlabCache) (n : Nat) (pl pu : URat) : Bool :=
  Nat.beq c.n n &&
  Nat.beq c.pL.num pl.num && Nat.beq c.pL.den pl.den &&
  Nat.beq c.pU.num pu.num && Nat.beq c.pU.den pu.den

private theorem ProbSlabCache.matchesSlab_props {c : ProbSlabCache} {n : Nat} {pl pu : URat}
    (h : c.matchesSlab n pl pu = true) :
    c.n = n ∧ c.pL = pl ∧ c.pU = pu := by
  unfold ProbSlabCache.matchesSlab at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hn, hpLn⟩, hpLd⟩, hpUn⟩, hpUd⟩
  have h1 := Nat.eq_of_beq_eq_true hn
  have h2 := Nat.eq_of_beq_eq_true hpLn
  have h3 := Nat.eq_of_beq_eq_true hpLd
  have h4 := Nat.eq_of_beq_eq_true hpUn
  have h5 := Nat.eq_of_beq_eq_true hpUd
  rcases c with ⟨cn, ⟨cplN, cplD⟩, ⟨cpuN, cpuD⟩, _, _, _⟩
  rcases pl with ⟨plN, plD⟩
  rcases pu with ⟨puN, puD⟩
  dsimp at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  exact ⟨rfl, rfl, rfl⟩

def ProbSlabCache.Valid (c : ProbSlabCache) : Prop :=
  (∀ (j : Nat) (pair : SInt × SInt),
    lookupListElem c.massTbl j = some pair → pair = binomNMassBoundsDI c.n c.pL c.pU j) ∧
  (∀ (k : Nat) (v : SInt),
    lookupListElem c.cumHiTbl k = some v →
      v = binomNCumHiAux c.n (DInterval.ofURat c.pL) (Nat.add k 1)) ∧
  (∀ (k : Nat) (v : DInterval),
    lookupListElem c.cdfMidTbl k = some v →
      v = binomNCdfMidAux c.n
        (DInterval.divNat (DInterval.add (DInterval.ofURat c.pL) (DInterval.ofURat c.pU)) 2)
        (Nat.add k 1))

private theorem lookup_buildMassBoundsTbl (n : Nat) (pl pu : URat) (len : Nat) :
    ∀ (start i : Nat) (pair : SInt × SInt),
      lookupListElem (buildMassBoundsTbl n pl pu len start) i = some pair →
      pair = binomNMassBoundsDI n pl pu (start + i) := by
  induction len with
  | zero => intro _ _ _ h; cases h
  | succ rem ih =>
    intro start i pair h
    cases i with
    | zero =>
      simp only [buildMassBoundsTbl, lookupListElem, Option.some.injEq] at h
      rw [← h, Nat.add_zero, binomNMassBoundsDIF_eq]
    | succ i' =>
      simp only [buildMassBoundsTbl, lookupListElem, forceCountNat_eq, id_eq] at h
      have := ih (Nat.add start 1) i' pair h
      rwa [show Nat.add start 1 + i' = start + (i' + 1) by change (start + 1) + i' = _; omega] at this

private theorem lookup_buildCumHiTbl (n : Nat) (plI : DInterval) (len : Nat) :
    ∀ (r : Nat) (acc : SInt) (i : Nat) (v : SInt),
      acc = binomNCumHiAux n plI r →
      lookupListElem (buildCumHiTbl n plI len r acc) i = some v →
      v = binomNCumHiAux n plI (r + i + 1) := by
  induction len with
  | zero => intro _ _ _ _ _ h; cases h
  | succ rem ih =>
    intro r acc i v hacc h
    cases i with
    | zero =>
      simp only [buildCumHiTbl, lookupListElem, forceCountSInt_eq, Option.some.injEq] at h
      rw [← h, hacc, binomNTermDIF_eq, Nat.add_zero]; rfl
    | succ i' =>
      simp only [buildCumHiTbl, lookupListElem, forceCountSInt_eq, forceCountNat_eq, id_eq] at h
      have hacc' : SInt.add acc (binomNTermDIF n plI r).hi = binomNCumHiAux n plI (Nat.add r 1) := by
        rw [hacc, binomNTermDIF_eq]; rfl
      have := ih (Nat.add r 1) _ i' v hacc' h
      rwa [show Nat.add r 1 + i' + 1 = r + (i' + 1) + 1 by change (r + 1) + i' + 1 = _; omega] at this

private theorem lookup_buildCdfMidTbl (n : Nat) (pmI : DInterval) (len : Nat) :
    ∀ (r : Nat) (acc : DInterval) (i : Nat) (v : DInterval),
      acc = binomNCdfMidAux n pmI r →
      lookupListElem (buildCdfMidTbl n pmI len r acc) i = some v →
      v = binomNCdfMidAux n pmI (r + i + 1) := by
  induction len with
  | zero => intro _ _ _ _ _ h; cases h
  | succ rem ih =>
    intro r acc i v hacc h
    cases i with
    | zero =>
      simp only [buildCdfMidTbl, lookupListElem, forceCountDI_eq, Option.some.injEq] at h
      rw [← h, hacc, binomNTermDIF_eq, Nat.add_zero]; rfl
    | succ i' =>
      simp only [buildCdfMidTbl, lookupListElem, forceCountDI_eq, forceCountNat_eq, id_eq] at h
      have hacc' : DInterval.add acc (binomNTermDIF n pmI r) = binomNCdfMidAux n pmI (Nat.add r 1) := by
        rw [hacc, binomNTermDIF_eq]; rfl
      have := ih (Nat.add r 1) _ i' v hacc' h
      rwa [show Nat.add r 1 + i' + 1 = r + (i' + 1) + 1 by change (r + 1) + i' + 1 = _; omega] at this

theorem buildProbSlabCache_valid (n : Nat) (pL pU : URat) :
    (buildProbSlabCache n pL pU).Valid := by
  unfold buildProbSlabCache
  simp only [forceURat_eq, forceCountDI_eq, forceCountNat_eq, id_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro j pair h
    simpa only [Nat.zero_add] using lookup_buildMassBoundsTbl n pL pU (Nat.add n 1) 0 j pair h
  · intro k v h
    simpa only [Nat.zero_add] using
      lookup_buildCumHiTbl n (DInterval.ofURat pL) (Nat.add n 1) 0 SInt.zero k v rfl h
  · intro k v h
    simpa only [Nat.zero_add] using
      lookup_buildCdfMidTbl n
        (DInterval.divNat (DInterval.add (DInterval.ofURat pL) (DInterval.ofURat pU)) 2)
        (Nat.add n 1) 0 DInterval.zero k v rfl h

def getMassBoundsCached (c : ProbSlabCache) (n : Nat) (pl pu : URat) (j : Nat) : SInt × SInt :=
  if c.matchesSlab n pl pu then
    match lookupListElem c.massTbl j with
    | some pair => pair
    | none => binomNMassBoundsDIF n pl pu j
  else binomNMassBoundsDIF n pl pu j

theorem getMassBoundsCached_eq {c : ProbSlabCache} (hc : c.Valid)
    (n : Nat) (pl pu : URat) (j : Nat) :
    getMassBoundsCached c n pl pu j = binomNMassBoundsDI n pl pu j := by
  unfold getMassBoundsCached
  cases hm : c.matchesSlab n pl pu with
  | false => exact binomNMassBoundsDIF_eq n pl pu j
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hn, hpl, hpu⟩ := ProbSlabCache.matchesSlab_props hm
    cases hl : lookupListElem c.massTbl j with
    | none => exact binomNMassBoundsDIF_eq n pl pu j
    | some pair =>
      have := hc.1 j pair hl
      rwa [hn, hpl, hpu] at this

def getCumHiCached (c : ProbSlabCache) (n : Nat) (pl pu : URat) (plI : DInterval) (k : Nat) : SInt :=
  if c.matchesSlab n pl pu then
    match lookupListElem c.cumHiTbl k with
    | some v => v
    | none => binomNCumHiAuxF n plI (Nat.add k 1)
  else binomNCumHiAuxF n plI (Nat.add k 1)

theorem getCumHiCached_eq {c : ProbSlabCache} (hc : c.Valid)
    (n : Nat) (pl pu : URat) (k : Nat) :
    getCumHiCached c n pl pu (DInterval.ofURat pl) k =
      binomNCumHiAux n (DInterval.ofURat pl) (Nat.add k 1) := by
  unfold getCumHiCached
  cases hm : c.matchesSlab n pl pu with
  | false => exact binomNCumHiAuxF_eq n _ _
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hn, hpl, _⟩ := ProbSlabCache.matchesSlab_props hm
    cases hl : lookupListElem c.cumHiTbl k with
    | none => exact binomNCumHiAuxF_eq n _ _
    | some v =>
      have := hc.2.1 k v hl
      rwa [hn, hpl] at this

def getCdfMidCached (c : ProbSlabCache) (n : Nat) (pl pu : URat) (pmI : DInterval) (k : Nat) : DInterval :=
  if c.matchesSlab n pl pu then
    match lookupListElem c.cdfMidTbl k with
    | some v => v
    | none => binomNCdfMidAuxF n pmI (Nat.add k 1)
  else binomNCdfMidAuxF n pmI (Nat.add k 1)

private theorem getCdfMidCached_eq {c : ProbSlabCache} (hc : c.Valid)
    (n : Nat) (pl pu : URat) (k : Nat) :
    getCdfMidCached c n pl pu
        (DInterval.divNat (DInterval.add (DInterval.ofURat pl) (DInterval.ofURat pu)) 2) k =
      binomNCdfMidAux n
        (DInterval.divNat (DInterval.add (DInterval.ofURat pl) (DInterval.ofURat pu)) 2)
        (Nat.add k 1) := by
  unfold getCdfMidCached
  cases hm : c.matchesSlab n pl pu with
  | false => exact binomNCdfMidAuxF_eq n _ _
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hn, hpl, hpu⟩ := ProbSlabCache.matchesSlab_props hm
    cases hl : lookupListElem c.cdfMidTbl k with
    | none => exact binomNCdfMidAuxF_eq n _ _
    | some v =>
      have := hc.2.2 k v hl
      rwa [hn, hpl, hpu] at this

/-- CPS `ProbSlabCache` materializer collapsing all three `(n + 1)`-element tables to flat literals. -/
def forceProbSlabCacheCPS {β : Type} (c : ProbSlabCache) (k : ProbSlabCache → β) : β :=
  forceCountNat c.n fun nF =>
    forceURat c.pL fun plF =>
      forceURat c.pU fun puF =>
        forceListCPS forceMassPairCPS c.massTbl fun mTbl =>
          forceListCPS forceCountSInt c.cumHiTbl fun chTbl =>
            forceListCPS forceCountDI c.cdfMidTbl fun cmTbl =>
              k ⟨nF, plF, puF, mTbl, chTbl, cmTbl⟩

theorem forceProbSlabCacheCPS_eq {β : Type} (c : ProbSlabCache) (k : ProbSlabCache → β) :
    forceProbSlabCacheCPS c k = k c := by
  rcases c with ⟨n, pl, pu, mT, chT, cmT⟩
  simp only [forceProbSlabCacheCPS, forceCountNat_eq, forceURat_eq,
    forceListCPS_eq forceMassPairCPS forceMassPairCPS_eq,
    forceListCPS_eq forceCountSInt forceCountSInt_eq,
    forceListCPS_eq forceCountDI forceCountDI_eq]

/-- Strict MGF product maximizer using `mulPowHiFast`. -/
def maxMgfNHiDIF (n j : Nat) (r0S r1S : SInt) (alI ahI : DInterval) : SInt :=
  let r0 : DInterval := ⟨r0S, r0S⟩
  let r1 : DInterval := ⟨r1S, r1S⟩
  let one := DInterval.ofNat 1
  let evalAt (aa : DInterval) : SInt :=
    forceCountDI aa fun aaF =>
      forceCountDI (DInterval.add one (DInterval.mul r0 (DInterval.sub one aaF))) fun b0 =>
        forceCountDI (DInterval.add one (DInterval.mul r1 aaF)) fun b1 =>
          mulPowHiFast b0 (Nat.sub n j) b1 j
  forceCountSInt (SInt.max (evalAt alI) (evalAt ahI)) fun baseHi =>
    if r0.posGuard && r1.posGuard then
      forceCountDI (DInterval.mulNat n (DInterval.mul r0 r1)) fun den =>
        if den.posGuard then
          let num := DInterval.sub
            (DInterval.mul (DInterval.mulNat j r1) (DInterval.add one r0))
            (DInterval.mulNat (Nat.sub n j) r0)
          forceCountDI (DInterval.divPos num den) fun st =>
            if SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi then
              forceCountSInt (SInt.max baseHi
                (evalAt ⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩)) id
            else baseHi
        else forceCountSInt (SInt.max baseHi (evalAt ⟨alI.lo, ahI.hi⟩)) id
    else baseHi

private theorem maxMgfNHiDIF_eq (n j : Nat) (r0S r1S : SInt) (alI ahI : DInterval) :
    maxMgfNHiDIF n j r0S r1S alI ahI = maxMgfNHiDI n j r0S r1S alI ahI := by
  unfold maxMgfNHiDIF maxMgfNHiDI
  simp only [forceCountDI_eq, forceCountSInt_eq, id_eq, mulPowHiFast_eq]

def ownMgfUpperNLoopDIF (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    List Nat → SInt → SInt
  | [], best => best
  | z :: zs, best =>
    forceCountDI (DInterval.mulNat z o0) fun zO0 =>
      forceCountDI (DInterval.mulNat z a1) fun za1 =>
        let cap50 := (DInterval.ofNat 50).lo
        if SInt.ble cap50 (SInt.max zO0.hi za1.hi) then
          ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best
        else
          forceCountDI (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)) fun den0 =>
            if !den0.posGuard then
              ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best
            else
              match expPos64CheckedF zO0, expHiAnyCheckedF (DInterval.mulNat z uhI) with
              | some ez0, some ezUh =>
                let one := DInterval.ofNat 1
                forceCountSInt (DInterval.mul (DInterval.divPos hiI den0)
                  (DInterval.sub (DInterval.sub ez0 one) zO0)).hi fun r0 =>
                  let r1Opt : Option SInt :=
                    if a1.posGuard then
                      forceCountDI (DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)) fun den1 =>
                        if !den1.posGuard then none
                        else
                          match expPos64CheckedF za1 with
                          | none => none
                          | some ez1 =>
                            forceOptSInt (some (DInterval.mul (DInterval.divPos hiI den1)
                              (DInterval.sub (DInterval.sub ez1 one) za1)).hi)
                    else if SInt.ble SInt.zero a1.lo then some SInt.zero else none
                  match r1Opt with
                  | none => ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best
                  | some r1 =>
                    forceCountSInt (maxMgfNHiDIF n k r0 r1 alI ahI) fun prod =>
                      forceCountSInt (DInterval.mul ⟨prod, prod⟩ ⟨ezUh, ezUh⟩).hi fun cand =>
                        forceCountSInt (SInt.min best cand) fun best' =>
                          ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best'
              | _, _ => ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best

theorem ownMgfUpperNLoopDIF_eq (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    ∀ (zs : List Nat) (best : SInt),
      ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI zs best =
        ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best
  | [], _ => rfl
  | z :: zs, best => by
    unfold ownMgfUpperNLoopDIF ownMgfUpperNLoopDI
    simp only [forceCountDI_eq, forceCountSInt_eq, expPos64CheckedF_eq, expHiAnyCheckedF_eq,
      forceOptSInt_eq, maxMgfNHiDIF_eq, ownMgfUpperNLoopDIF_eq n k hiI qLo plLo o0 a1 alI ahI uhI zs]
    convert rfl

def ownMgfUpperNDIF (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) : SInt :=
  let oneS := (DInterval.ofNat 1).lo
  if !SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo then oneS
  else ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI [2, 4, 6, 8] oneS

private theorem ownMgfUpperNDIF_eq (n k : Nat) (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    ownMgfUpperNDIF n k hiI qLo plLo o0 a1 alI ahI uhI =
      ownMgfUpperNDI n k hiI qLo plLo o0 a1 alI ahI uhI := by
  unfold ownMgfUpperNDIF ownMgfUpperNDI
  simp only [ownMgfUpperNLoopDIF_eq]

def buildIncProductsNDIF (n : Nat) (hiI qLo plLo o0 a1 ulI uhI : DInterval) :
    List Nat → Option (List IncMgfProd)
  | [] => some []
  | z :: zs =>
    match buildIncProductsNDIF n hiI qLo plLo o0 a1 ulI uhI zs with
    | none => none
    | some rest =>
      forceCountDI (DInterval.mulNat z o0) fun zO0 =>
        forceCountDI (DInterval.mulNat z a1) fun za1 =>
          let cap50 := (DInterval.ofNat 50).lo
          if SInt.ble cap50 (SInt.max zO0.hi za1.hi) then
            some rest
          else
            forceCountDI (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)) fun den0 =>
              if !den0.posGuard then none
              else
                match expPos64CheckedF zO0, expHiAnyCheckedF (DInterval.mulNat z ulI),
                      expHiAnyCheckedF (DInterval.mulNat z uhI) with
                | some ez0, some fl, some fh =>
                  let one := DInterval.ofNat 1
                  forceCountSInt (DInterval.mul (DInterval.divPos hiI den0)
                    (DInterval.sub (DInterval.sub ez0 one) zO0)).hi fun r0 =>
                    if a1.posGuard then
                      forceCountDI (DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)) fun den1 =>
                        if !den1.posGuard then none
                        else
                          match expPos64CheckedF za1 with
                          | none => none
                          | some ez1 =>
                            forceCountSInt (DInterval.mul (DInterval.divPos hiI den1)
                              (DInterval.sub (DInterval.sub ez1 one) za1)).hi fun r1 =>
                              some (⟨z, r0, r1, fl, fh⟩ :: rest)
                    else if SInt.ble SInt.zero a1.lo then
                      some (⟨z, r0, SInt.zero, fl, fh⟩ :: rest)
                    else none
                | _, _, _ => none

theorem buildIncProductsNDIF_eq (n : Nat) (hiI qLo plLo o0 a1 ulI uhI : DInterval) :
    ∀ zs : List Nat,
      buildIncProductsNDIF n hiI qLo plLo o0 a1 ulI uhI zs =
        buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI zs
  | [] => rfl
  | z :: zs => by
    unfold buildIncProductsNDIF buildIncProductsNDI
    simp only [forceCountDI_eq, forceCountSInt_eq, expPos64CheckedF_eq,
      buildIncProductsNDIF_eq n hiI qLo plLo o0 a1 ulI uhI zs, expHiAnyCheckedF_eq]
    convert rfl

/-- Pre-evaluated `j`-invariant quantities of `IncMgfProd`. -/
structure PrepMgfProd where
  pr : IncMgfProd
  bL0 : DInterval
  bL1 : DInterval
  bH0 : DInterval
  bH1 : DInterval
  den : DInterval
  invDen : DInterval
  onePlusR0 : DInterval

def prepMgfProdsCPS {β : Type} (n : Nat) (alI ahI : DInterval) :
    List IncMgfProd → (List PrepMgfProd → β) → β
  | [], k => k []
  | pr :: prs, k =>
    let one := DInterval.ofNat 1
    let r0 : DInterval := ⟨pr.r0, pr.r0⟩
    let r1 : DInterval := ⟨pr.r1, pr.r1⟩
    forceCountDI (DInterval.add one (DInterval.mul r0 (DInterval.sub one alI))) fun bL0 =>
      forceCountDI (DInterval.add one (DInterval.mul r1 alI)) fun bL1 =>
        forceCountDI (DInterval.add one (DInterval.mul r0 (DInterval.sub one ahI))) fun bH0 =>
          forceCountDI (DInterval.add one (DInterval.mul r1 ahI)) fun bH1 =>
            forceCountDI (DInterval.mulNat n (DInterval.mul r0 r1)) fun den =>
              forceCountDI (DInterval.invPos den) fun invDen =>
                forceCountDI (DInterval.add one r0) fun onePlusR0 =>
                  prepMgfProdsCPS n alI ahI prs fun rest =>
                    k (⟨pr, bL0, bL1, bH0, bH1, den, invDen, onePlusR0⟩ :: rest)

def evalPrepMgfHi (n j : Nat) (alI ahI : DInterval) (pp : PrepMgfProd) : SInt :=
  let pr := pp.pr
  let r0 : DInterval := ⟨pr.r0, pr.r0⟩
  let r1 : DInterval := ⟨pr.r1, pr.r1⟩
  let one := DInterval.ofNat 1
  let nj := Nat.sub n j
  let evalAt (aa : DInterval) : SInt :=
    forceCountDI aa fun aaF =>
      forceCountDI (DInterval.add one (DInterval.mul r0 (DInterval.sub one aaF))) fun b0 =>
        forceCountDI (DInterval.add one (DInterval.mul r1 aaF)) fun b1 =>
          mulPowHiFast b0 nj b1 j
  let hiL := mulPowHiFast pp.bL0 nj pp.bL1 j
  let hiH := mulPowHiFast pp.bH0 nj pp.bH1 j
  forceCountSInt (SInt.max hiL hiH) fun baseHi =>
    if r0.posGuard && r1.posGuard then
      if pp.den.posGuard then
        let num := DInterval.sub
          (DInterval.mul (DInterval.mulNat j r1) pp.onePlusR0)
          (DInterval.mulNat nj r0)
        forceCountDI (DInterval.mul num pp.invDen) fun st =>
          if SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi then
            forceCountSInt (SInt.max baseHi
              (evalAt ⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩)) id
          else baseHi
      else forceCountSInt (SInt.max baseHi (evalAt ⟨alI.lo, ahI.hi⟩)) id
    else baseHi

def mkPrepMgfProd (n : Nat) (alI ahI : DInterval) (pr : IncMgfProd) : PrepMgfProd :=
  let one := DInterval.ofNat 1
  let r0 : DInterval := ⟨pr.r0, pr.r0⟩
  let r1 : DInterval := ⟨pr.r1, pr.r1⟩
  let bL0 := DInterval.add one (DInterval.mul r0 (DInterval.sub one alI))
  let bL1 := DInterval.add one (DInterval.mul r1 alI)
  let bH0 := DInterval.add one (DInterval.mul r0 (DInterval.sub one ahI))
  let bH1 := DInterval.add one (DInterval.mul r1 ahI)
  let den := DInterval.mulNat n (DInterval.mul r0 r1)
  ⟨pr, bL0, bL1, bH0, bH1, den, DInterval.invPos den, DInterval.add one r0⟩

theorem prepMgfProdsCPS_eq {β : Type} (n : Nat) (alI ahI : DInterval) :
    ∀ (prs : List IncMgfProd) (k : List PrepMgfProd → β),
      prepMgfProdsCPS n alI ahI prs k = k (prs.map (mkPrepMgfProd n alI ahI))
  | [], _ => rfl
  | pr :: prs, k => by
    unfold prepMgfProdsCPS
    simp only [forceCountDI_eq, List.map_cons, prepMgfProdsCPS_eq n alI ahI prs]
    rfl

private theorem mkPrepMgfProd_pr (n : Nat) (alI ahI : DInterval) (pr : IncMgfProd) :
    (mkPrepMgfProd n alI ahI pr).pr = pr := rfl

private theorem evalPrepMgfHi_mk (n j : Nat) (alI ahI : DInterval) (pr : IncMgfProd) :
    evalPrepMgfHi n j alI ahI (mkPrepMgfProd n alI ahI pr) =
      maxMgfNHiDI n j pr.r0 pr.r1 alI ahI := by
  unfold evalPrepMgfHi mkPrepMgfProd maxMgfNHiDI DInterval.divPos
  simp only [forceCountDI_eq, forceCountSInt_eq, id_eq, mulPowHiFast_eq]

def evalIncMgfNCandsF (expTbl : List (Option DInterval))
    (n j k : Nat) (alI ahI : DInterval) (curRight curVal curLip : SInt) :
    List PrepMgfProd → Option (SInt × SInt × SInt)
  | [] => some (curRight, curVal, curLip)
  | pp :: pps =>
    let pr := pp.pr
    forceCountSInt (evalPrepMgfHi n j alI ahI pp) fun mgfHi =>
      forceCountNat (Nat.mul pr.z (Nat.sub j k)) fun mExp =>
        match evalExpNegOfNatCached expTbl mExp with
        | none => none
        | some eNeg =>
          forceCountSInt (DInterval.mul ⟨mgfHi, mgfHi⟩ ⟨eNeg.hi, eNeg.hi⟩).hi fun cHi =>
            let cPt : DInterval := ⟨cHi, cHi⟩
            forceCountSInt (DInterval.mul cPt ⟨pr.fh, pr.fh⟩).hi fun rCand =>
              forceCountSInt (DInterval.mul cPt ⟨pr.fl, pr.fl⟩).hi fun lVal =>
                forceCountSInt (DInterval.mul (DInterval.mulNat pr.z cPt) ⟨pr.fh, pr.fh⟩).hi fun lLip =>
                  forceCountSInt (SInt.min curRight rCand) fun nextRight =>
                    if SInt.blt lVal curVal then
                      evalIncMgfNCandsF expTbl n j k alI ahI nextRight lVal lLip pps
                    else
                      evalIncMgfNCandsF expTbl n j k alI ahI nextRight curVal curLip pps

theorem evalIncMgfNCandsF_eq {expTbl : List (Option DInterval)}
    (hexp : ExpNegTblValid expTbl) (n j k : Nat) (alI ahI : DInterval) :
    ∀ (prs : List IncMgfProd) (curRight curVal curLip : SInt),
      evalIncMgfNCandsF expTbl n j k alI ahI curRight curVal curLip
          (prs.map (mkPrepMgfProd n alI ahI)) =
        evalIncMgfNCands n j k alI ahI curRight curVal curLip prs
  | [], _, _, _ => rfl
  | pr :: prs, curRight, curVal, curLip => by
    simp only [List.map_cons]
    unfold evalIncMgfNCandsF evalIncMgfNCands
    simp only [forceCountSInt_eq, forceCountNat_eq, evalPrepMgfHi_mk, mkPrepMgfProd_pr,
      evalExpNegOfNatCached_eq hexp, evalIncMgfNCandsF_eq hexp n j k alI ahI prs]
    convert rfl

def incomingLoopNDIF (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (pprods : List PrepMgfProd) : Nat → Nat → Option (SInt × SInt × SInt)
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
    forceCountSInt (SInt.min direct.hi coupled.hi) fun vS =>
      forceCountDI (DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI) fun dl =>
        forceCountDI (DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI) fun dh =>
          if SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard then
            let vPt : DInterval := ⟨vS, vS⟩
            forceCountDI (DInterval.sq dl) fun dl2 =>
              forceCountDI (DInterval.sq dh) fun dh2 =>
                forceCountDI (DInterval.add vPt dl2) fun denR =>
                  forceCountDI (DInterval.add vPt dh2) fun denL =>
                    if denR.posGuard && denL.posGuard then
                      forceCountSInt (DInterval.divPos vPt denR).hi fun r0Cand =>
                        forceCountSInt (DInterval.divPos vPt denL).hi fun l0Val =>
                          let lipOpt : Option SInt :=
                            if Nat.beq vS.mag 0 then some SInt.zero
                            else if SInt.ble vS (DInterval.mulNat 3 dl2).lo then
                              let sqR := DInterval.sq denR
                              if sqR.posGuard then
                                forceOptSInt (some
                                  (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dl) sqR).hi)
                              else none
                            else if SInt.ble (DInterval.mulNat 3 dh2).hi vS then
                              let sqL := DInterval.sq denL
                              if sqL.posGuard then
                                forceOptSInt (some
                                  (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dh) sqL).hi)
                              else none
                            else
                              match sqrtCheckedF (DInterval.mulNat 3 vPt) with
                              | none => none
                              | some sr3V =>
                                if sr3V.posGuard then
                                  forceOptSInt (some (DInterval.divPos (DInterval.ofURat ⟨9, 8⟩) sr3V).hi)
                                else none
                          match lipOpt with
                          | none => none
                          | some lip0 =>
                            match evalIncMgfNCandsF expTbl n j k alI ahI r0Cand l0Val lip0 pprods,
                                  incomingLoopNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV pprods
                                    rem (forceCountNat (Nat.add j 1) id) with
                            | some (bestR, bestL, bestLip), some (accR, accL, accLip) =>
                              let (_, bjHi) := getMassBoundsCached pCache n pl pu j
                              let mjPt : DInterval := ⟨bjHi, bjHi⟩
                              forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestR, bestR⟩).hi accR) fun outR =>
                                forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestL, bestL⟩).hi accL) fun outL =>
                                  forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestLip, bestLip⟩).hi accLip) fun outLip =>
                                    some (outR, outL, outLip)
                            | _, _ => none
                    else none
          else none

private theorem incomingLoopNDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (prods : List IncMgfProd) (rem : Nat) :
    ∀ j : Nat,
      incomingLoopNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (prods.map (mkPrepMgfProd n alI ahI)) rem j =
        incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods rem j := by
  induction rem with
  | zero => intro j; rfl
  | succ rem' ih =>
    intro j
    unfold incomingLoopNDIF incomingLoopNDI
    simp only [forceCountSInt_eq, forceCountDI_eq, forceCountNat_eq, id_eq,
      forceOptSInt_eq, sqrtCheckedF_eq, evalIncMgfNCandsF_eq hexp, ih, getMassBoundsCached_eq hpc]
    convert rfl

def incomingPerCountNDIF (phi0F : DInterval) (expTbl : List (Option DInterval))
    (pCache : ProbSlabCache) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    Option (SInt × SInt × SInt × SInt) :=
  let one := DInterval.ofNat 1
  forceCountDI (DInterval.sub one ⟨puI.hi, puI.hi⟩) fun qLo =>
    let plLo : DInterval := ⟨plI.lo, plI.lo⟩
    let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
    if nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo then
      match buildIncProductsNDIF n hiI qLo plLo o0 a1 ulI uhI [2, 3, 4, 6, 8] with
      | none => none
      | some prods =>
        prepMgfProdsCPS n alI ahI prods fun pprods =>
          match incomingLoopNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV pprods
                  (Nat.sub n k) (Nat.add k 1) with
          | none => none
          | some (incR, incL, incLip) =>
            let t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
            let t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat n plI)
            forceCountSInt (SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                                     (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))) fun tHi =>
              forceCountDI (DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)) fun expDen =>
                if !expDen.posGuard then none
                else
                  forceCountDI (DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen) fun expArg =>
                    if SInt.blt expArg.hi (DInterval.ofNat 10).lo then
                      match sqrtCheckedF (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩),
                            expNegNonnegCheckedF expArg with
                      | some srDen, some eNeg =>
                        if srDen.posGuard then
                          forceCountSInt (DInterval.divPos (DInterval.mul phi0F eNeg) srDen).lo fun gaussLip =>
                            forceCountSInt (if SInt.ble incLip gaussLip then SInt.min incR incL else incR) fun incTot =>
                              some (incTot, incL, incLip, gaussLip)
                        else none
                      | _, _ => none
                    else
                      some (incR, incL, incLip, SInt.zero)
    else none

private theorem incomingPerCountNDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountNDIF phi0DI expTbl pCache n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountNDI n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountNDIF incomingPerCountNDI
  rw [forceCountDI_eq]
  dsimp only
  cases ({ lo := nVl.lo, hi := nVh.hi } : DInterval).posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [buildIncProductsNDIF_eq]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => rfl
    | some prods =>
      dsimp only
      rw [prepMgfProdsCPS_eq, incomingLoopNDIF_eq hexp hpc]
      cases incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I
          ⟨nVl.lo, nVh.hi⟩ prods (Nat.sub n k) (Nat.add k 1) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨incR, incL, incLip⟩
        simp only [forceCountSInt_eq, forceCountDI_eq, sqrtCheckedF_eq, expNegNonnegCheckedF_eq]
        convert rfl

def centeredBinomGaussNEndDIF (phi0F : DInterval) (n k : Nat)
    (pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd : DInterval) : Option SInt :=
  forceCountSInt (DInterval.add nVl lamEnd).lo fun denLo =>
    forceCountSInt (DInterval.add nVh lamEnd).hi fun denHi =>
      if SInt.ble denLo denHi then
        let denC : DInterval := ⟨denLo, denHi⟩
        if denC.posGuard then
          match sqrtCheckedF denC with
          | none => none
          | some srC =>
            if srC.posGuard then
              forceCountDI (DInterval.sub (DInterval.add (DInterval.ofNat k) ulI)
                (DInterval.mulNat n pI)) fun numC =>
                forceCountDI (DInterval.mulNat 2 denC) fun twoDen =>
                  forceCountDI (DInterval.mul twoDen srC) fun twoDenSr =>
                    if twoDen.posGuard && twoDenSr.posGuard then
                      match expNegNonnegCheckedF (DInterval.divPos (DInterval.sq numC) twoDen) with
                      | none => none
                      | some ePhi =>
                        forceCountDI (DInterval.mul phi0F ePhi) fun phiC =>
                          let one := DInterval.ofNat 1
                          let termInner := DInterval.add
                            (DInterval.divPos (DInterval.ofNat n) srC)
                            (DInterval.divPos
                              (DInterval.mul (DInterval.mulNat n numC)
                                (DInterval.sub one (DInterval.mulNat 2 pI)))
                              twoDenSr)
                          forceCountDI (DInterval.add bd (DInterval.mul phiC termInner)) fun derivC =>
                            forceCountSInt (SInt.max (SInt.absVal derivC.lo)
                              (SInt.absVal derivC.hi)) fun devMag =>
                              forceCountSInt (DInterval.mul ⟨devMag, devMag⟩ wI).hi fun devS =>
                                forceCountDI (DInterval.sub (DInterval.add (DInterval.ofNat k) ulI)
                                  (DInterval.mulNat n pmI)) fun numMid =>
                                  forceCountDI (DInterval.add (DInterval.mulNat n vmI) lamEnd) fun denMid =>
                                    match normalLowerAnyDIF phi0F numMid denMid with
                                    | none => none
                                    | some normMidLo =>
                                      forceOptSInt (some (SInt.add
                                        (DInterval.sub cdfMid ⟨normMidLo, normMidLo⟩).hi devS))
                    else none
            else none
        else none
      else none

private theorem centeredBinomGaussNEndDIF_eq (n k : Nat)
    (pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd : DInterval) :
    centeredBinomGaussNEndDIF phi0DI n k pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd =
      centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd := by
  unfold centeredBinomGaussNEndDIF centeredBinomGaussNEndDI
  simp only [forceCountSInt_eq, forceCountDI_eq, sqrtCheckedF_eq,
    expNegNonnegCheckedF_eq, normalLowerAnyDIF_eq, forceOptSInt_eq]
  convert rfl

def centeredBinomGaussNDIF (phi0F : DInterval) (pCache : ProbSlabCache)
    (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI ulI nVl nVh : DInterval) : Option SInt :=
  forceCountDI (DInterval.divNat (DInterval.add plI puI) 2) fun pmI =>
    forceCountDI (DInterval.divNat (DInterval.sub puI plI) 2) fun wI =>
      let one := DInterval.ofNat 1
      forceCountDI (DInterval.sub one pI) fun oneSubP =>
        if oneSubP.posGuard then
          forceCountDI (getCdfMidCached pCache n pl pu pmI k) fun cdfMid =>
            let (bkLo, bkHi) := getMassBoundsCached pCache n pl pu k
            forceCountDI (DInterval.neg
              (DInterval.divPos (DInterval.mulNat (Nat.sub n k) ⟨bkLo, bkHi⟩) oneSubP)) fun bd =>
              forceCountDI (DInterval.mul pmI (DInterval.sub one pmI)) fun vmI =>
                match centeredBinomGaussNEndDIF phi0F n k pI pmI wI vmI cdfMid bd ulI nVl nVh loI,
                      centeredBinomGaussNEndDIF phi0F n k pI pmI wI vmI cdfMid bd ulI nVl nVh hiI with
                | some ansLo, some ansHi => forceOptSInt (some (SInt.max ansLo ansHi))
                | _, _ => none
        else none

theorem centeredBinomGaussNDIF_eq {pCache : ProbSlabCache} (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (pI loI hiI ulI nVl nVh : DInterval) :
    centeredBinomGaussNDIF phi0DI pCache n k pl pu
        (DInterval.ofURat pl) (DInterval.ofURat pu) pI loI hiI ulI nVl nVh =
      centeredBinomGaussNDI n k pl pu
        (DInterval.ofURat pl) (DInterval.ofURat pu) pI loI hiI ulI nVl nVh := by
  unfold centeredBinomGaussNDIF centeredBinomGaussNDI
  simp only [forceCountDI_eq, getCdfMidCached_eq hpc, getMassBoundsCached_eq hpc,
    centeredBinomGaussNEndDIF_eq, forceOptSInt_eq]
  convert rfl

def ownCdfSingleNDIF (n k bIdx : Nat) (uhI s0 s1 : DInterval) (o1S a0S a1S : SInt) : Option SInt :=
  if Nat.beq k 0 then none
  else
    let one := DInterval.ofNat 1
    let oneS := one.lo
    let bU := finiteSingleBufferAt bIdx
    forceCountDI (DInterval.ofURat bU) fun bI_buf =>
      let a0Pt : DInterval := ⟨a0S, a0S⟩
      let a1Pt : DInterval := ⟨a1S, a1S⟩
      let o1Pt : DInterval := ⟨o1S, o1S⟩
      forceCountDI (DInterval.add (DInterval.add uhI bI_buf)
        (DInterval.mulNat (Nat.sub k 1) a1Pt)) fun bThresh =>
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
        forceCountSInt probLo fun probLoF =>
          let oneSubP := DInterval.sub one ⟨probLoF, probLoF⟩
          forceCountSInt (fastPowDI ⟨oneSubP.hi, oneSubP.hi⟩ k).hi fun powHi =>
            forceCountSInt (SInt.maxZero (SInt.sub oneS powHi)) fun unionLo =>
              forceCountSInt (DInterval.mulNat (Nat.sub n k) s0).hi fun v0Hi =>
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
                forceCountSInt bufLo fun bufLoF =>
                  let bestLo := (DInterval.mul ⟨unionLo, unionLo⟩ ⟨bufLoF, bufLoF⟩).lo
                  forceOptSInt (some (SInt.sub oneS bestLo))

private theorem ownCdfSingleNDIF_eq (n k bIdx : Nat) (uhI s0 s1 : DInterval) (o1S a0S a1S : SInt) :
    ownCdfSingleNDIF n k bIdx uhI s0 s1 o1S a0S a1S =
      ownCdfSingleNDI n k bIdx uhI s0 s1 o1S a0S a1S := by
  unfold ownCdfSingleNDIF ownCdfSingleNDI
  simp only [forceCountDI_eq, forceCountSInt_eq, fastPowDI_eq, forceOptSInt_eq]

/-! ## Pre-forced Global Constants & Strict Stage 1 / Sharp-Gate / Cubic / Quartic Mirrors -/

def globalPhi0F : DInterval := ⟨⟨false, 459949134171207559⟩, ⟨false, 459949134172360482⟩⟩

theorem globalPhi0F_eq : globalPhi0F = phi0DI := by
  prawitz_kernel_eq_rfl

def globalSigma10F : DInterval := ⟨⟨false, 3645857917945947428⟩, ⟨false, 3645857917945947429⟩⟩

theorem globalSigma10F_eq : globalSigma10F = sigma10DI := by
  prawitz_kernel_eq_rfl

def globalQuarticKF : DInterval := ⟨⟨false, 5589451320042127276⟩, ⟨false, 5589451320042127278⟩⟩

theorem globalQuarticKF_eq : globalQuarticKF = quarticKDI := by
  prawitz_kernel_eq_rfl

def globalExpNegTbl : List (Option DInterval) :=
  [some ⟨⟨false, 1152921504606846912⟩, ⟨false, 1152921504606846976⟩⟩,
  some ⟨⟨false, 424136118829305218⟩, ⟨false, 424136118829305411⟩⟩,
  some ⟨⟨false, 156030958375549254⟩, ⟨false, 156030958375549344⟩⟩,
  some ⟨⟨false, 57400581772641642⟩, ⟨false, 57400581772641671⟩⟩,
  some ⟨⟨false, 21116493945435081⟩, ⟨false, 21116493945435095⟩⟩,
  some ⟨⟨false, 7768323992146801⟩, ⟨false, 7768323992146809⟩⟩,
  some ⟨⟨false, 2857806689069673⟩, ⟨false, 2857806689069676⟩⟩,
  some ⟨⟨false, 1051328327750961⟩, ⟨false, 1051328327750963⟩⟩,
  some ⟨⟨false, 386762077700730⟩, ⟨false, 386762077700731⟩⟩,
  some ⟨⟨false, 142281817010850⟩, ⟨false, 142281817010851⟩⟩,
  some ⟨⟨false, 52342555330809⟩, ⟨false, 52342555330810⟩⟩,
  some ⟨⟨false, 19255750004583⟩, ⟨false, 19255750004584⟩⟩,
  some ⟨⟨false, 7083794551023⟩, ⟨false, 7083794551024⟩⟩,
  some ⟨⟨false, 2605982380803⟩, ⟨false, 2605982380804⟩⟩,
  some ⟨⟨false, 958687341952⟩, ⟨false, 958687341953⟩⟩,
  some ⟨⟨false, 352681363615⟩, ⟨false, 352681363616⟩⟩,
  some ⟨⟨false, 129744222958⟩, ⟨false, 129744222959⟩⟩,
  some ⟨⟨false, 47730232237⟩, ⟨false, 47730232238⟩⟩,
  some ⟨⟨false, 17558971162⟩, ⟨false, 17558971163⟩⟩,
  some ⟨⟨false, 6459584498⟩, ⟨false, 6459584499⟩⟩,
  some ⟨⟨false, 2376348335⟩, ⟨false, 2376348336⟩⟩,
  some ⟨⟨false, 874209697⟩, ⟨false, 874209698⟩⟩,
  some ⟨⟨false, 321603775⟩, ⟨false, 321603776⟩⟩,
  some ⟨⟨false, 118311417⟩, ⟨false, 118311418⟩⟩,
  some ⟨⟨false, 43524337⟩, ⟨false, 43524338⟩⟩,
  some ⟨⟨false, 16011709⟩, ⟨false, 16011710⟩⟩,
  some ⟨⟨false, 5890378⟩, ⟨false, 5890379⟩⟩,
  some ⟨⟨false, 2166949⟩, ⟨false, 2166950⟩⟩,
  some ⟨⟨false, 797176⟩, ⟨false, 797177⟩⟩,
  some ⟨⟨false, 293264⟩, ⟨false, 293265⟩⟩,
  some ⟨⟨false, 107886⟩, ⟨false, 107887⟩⟩,
  some ⟨⟨false, 39689⟩, ⟨false, 39690⟩⟩,
  some ⟨⟨false, 14600⟩, ⟨false, 14601⟩⟩,
  some ⟨⟨false, 5371⟩, ⟨false, 5372⟩⟩,
  some ⟨⟨false, 1976⟩, ⟨false, 1977⟩⟩,
  some ⟨⟨false, 726⟩, ⟨false, 727⟩⟩,
  some ⟨⟨false, 267⟩, ⟨false, 268⟩⟩,
  some ⟨⟨false, 98⟩, ⟨false, 99⟩⟩,
  some ⟨⟨false, 36⟩, ⟨false, 37⟩⟩,
  some ⟨⟨false, 13⟩, ⟨false, 14⟩⟩,
  some ⟨⟨false, 4⟩, ⟨false, 5⟩⟩,
  some ⟨⟨false, 1⟩, ⟨false, 2⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩,
  some ⟨⟨false, 0⟩, ⟨false, 1⟩⟩]

private theorem globalExpNegTbl_eq : globalExpNegTbl = buildExpNegNatTbl 130 0 := by
  prawitz_kernel_eq_rfl

theorem globalExpNegTbl_valid : ExpNegTblValid globalExpNegTbl := by
  rw [globalExpNegTbl_eq]
  exact buildExpNegNatTbl_valid 130

def boundedCubicLoDIF (sI : DInterval) (aS : SInt) : Option SInt :=
  if SInt.blt aS SInt.zero then none
  else if Nat.beq aS.mag 0 then
    if SInt.ble sI.hi SInt.zero then some SInt.zero else none
  else
    let aPt : DInterval := ⟨aS, aS⟩
    if aPt.posGuard then
      forceCountDI (DInterval.sq aPt) fun a2 =>
        let a2Half := DInterval.divNat a2 2
        if SInt.ble sI.hi a2Half.lo then
          let xPt : DInterval := ⟨sI.hi, sI.hi⟩
          forceOptSInt (some (DInterval.sub (DInterval.divPos (DInterval.sq xPt) aPt) (DInterval.mul aPt xPt)).lo)
        else if SInt.ble a2Half.hi sI.lo then
          let xPt : DInterval := ⟨sI.lo, sI.lo⟩
          forceOptSInt (some (DInterval.sub (DInterval.divPos (DInterval.sq xPt) aPt) (DInterval.mul aPt xPt)).lo)
        else
          forceOptSInt (some (DInterval.neg (DInterval.divNat (DInterval.mul a2 aPt) 4)).lo)
    else none

private theorem pow3_eq_mul_sq (a : DInterval) : DInterval.pow a 3 = DInterval.mul (DInterval.sq a) a := rfl

theorem boundedCubicLoDIF_eq (sI : DInterval) (aS : SInt) :
    boundedCubicLoDIF sI aS = boundedCubicLoDI sI aS := by
  unfold boundedCubicLoDIF boundedCubicLoDI
  simp only [forceCountDI_eq, forceOptSInt_eq, pow3_eq_mul_sq]

def cubicUpperHiDIF (sI : DInterval) (oS : SInt) : Option SInt :=
  if SInt.blt oS SInt.zero then none
  else if Nat.beq oS.mag 0 then
    if SInt.ble sI.hi SInt.zero then some SInt.zero else none
  else
    let oPt : DInterval := ⟨oS, oS⟩
    if oPt.posGuard then
      forceCountDI (DInterval.sq oPt) fun o2 =>
        let o2Half := DInterval.divNat o2 2
        if SInt.ble sI.hi o2Half.lo then
          let xPt : DInterval := ⟨sI.hi, sI.hi⟩
          forceOptSInt (some (DInterval.sub (DInterval.mul oPt xPt) (DInterval.divPos (DInterval.sq xPt) oPt)).hi)
        else if SInt.ble o2Half.hi sI.lo then
          let xPt : DInterval := ⟨sI.lo, sI.lo⟩
          forceOptSInt (some (DInterval.sub (DInterval.mul oPt xPt) (DInterval.divPos (DInterval.sq xPt) oPt)).hi)
        else
          forceOptSInt (some (DInterval.divNat (DInterval.mul o2 oPt) 4).hi)
    else none

theorem cubicUpperHiDIF_eq (sI : DInterval) (oS : SInt) :
    cubicUpperHiDIF sI oS = cubicUpperHiDI sI oS := by
  unfold cubicUpperHiDIF cubicUpperHiDI
  simp only [forceCountDI_eq, forceOptSInt_eq, pow3_eq_mul_sq]

def concave4DIF (vInt aa : DInterval) : DInterval :=
  forceCountDI (DInterval.sq aa) fun aa2 =>
    let aa2Mul3 := DInterval.mulNat 3 aa2
    let aa2Half := DInterval.divNat aa2 2
    let vlPt : DInterval := ⟨vInt.lo, vInt.lo⟩
    let vhPt : DInterval := ⟨vInt.hi, vInt.hi⟩
    let evalAt (vPt : DInterval) : DInterval :=
      DInterval.sub (DInterval.mul aa2Mul3 vPt) (DInterval.mulNat 3 (DInterval.sq vPt))
    let loV := SInt.min (evalAt vlPt).lo (evalAt vhPt).lo
    let hiV :=
      if SInt.ble vInt.hi aa2Half.lo then (evalAt vhPt).hi
      else if SInt.ble aa2Half.hi vInt.lo then (evalAt vlPt).hi
      else (DInterval.divNat (DInterval.mulNat 3 (DInterval.sq aa2)) 4).hi
    forceCountDI ⟨loV, hiV⟩ id

private theorem pow4_eq_sq_sq (a : DInterval) : DInterval.pow a 4 = DInterval.sq (DInterval.sq a) := rfl

private theorem concave4DIF_eq (vInt aa : DInterval) :
    concave4DIF vInt aa = concave4DI vInt aa := by
  unfold concave4DIF concave4DI
  simp only [forceCountDI_eq, id_eq, pow4_eq_sq_sq]

def buildLeafQuarticBaseBNDIF (n k : Nat)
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
  let conc := concave4DIF vInt aa
  let negMass := DInterval.neg massLo
  forceCountDI (DInterval.sq aa) fun aa2 =>
    forceCountDI (DInterval.add
      (DInterval.divPos
        (DInterval.mul negMass
          (DInterval.sub (DInterval.add conc (DInterval.mulNat 3 j4)) suppCost)) denomQ) interI) fun sc0 =>
      forceCountDI (DInterval.add
        (DInterval.divPos
          (DInterval.mul negMass
            (DInterval.neg (DInterval.mulNat 2 (DInterval.mul aa2 aa)))) denomQ) driftI) fun sc1 =>
        forceCountDI (DInterval.divPos
          (DInterval.mul negMass
            (DInterval.sub (DInterval.mulNat 3 aa2) (DInterval.mulNat 6 vInt))) denomQ) fun sc2 =>
          forceCountDI (DInterval.divPos (DInterval.mul negMass (DInterval.neg one)) denomQ) fun sc4 =>
            (bernstein4BoundsDI ⟨sc0, sc1, sc2, DInterval.zero, sc4⟩ ulI uhI).2

private theorem buildLeafQuarticBaseBNDIF_eq (n k : Nat)
    (ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt : DInterval)
    (bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS : SInt) :
    buildLeafQuarticBaseBNDIF n k ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt
        bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS =
      buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt
        bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS := by
  unfold buildLeafQuarticBaseBNDIF buildLeafQuarticBaseBNDI
  simp only [concave4DIF_eq, forceCountDI_eq, pow3_eq_mul_sq]

def buildGeneralLeafPlanesDIF (sigma10F : DInterval) (rhoHi : URat)
    (plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt : DInterval)
    (a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS : SInt) :
    List (DInterval × DInterval × DInterval) × SInt :=
  let one := DInterval.ofNat 1
  let ssLo : DInterval := ⟨sigma10F.lo, sigma10F.lo⟩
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
    (DInterval.ofURat rhoHi).hi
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
        let (binLo, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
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

private theorem buildGeneralLeafPlanesDIF_eq (rhoHi : URat)
    (plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt : DInterval)
    (a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS : SInt) :
    buildGeneralLeafPlanesDIF sigma10DI rhoHi plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt
        a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS =
      buildGeneralLeafPlanesDI rhoHi plI puI vlLo vhHi s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt
        a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS := rfl

def sharpGatesPosDIF (sigma10F plI puI vlI s0I s1I : DInterval) (o0S o1S dS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  let twoDS := SInt.add dS dS
  if !SInt.blt twoDS one.lo then false
  else
    let oneSub2d := DInterval.sub one ⟨twoDS, twoDS⟩
    let termV := DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) oneSub2d
    let ssHi : DInterval := ⟨sigma10F.hi, sigma10F.hi⟩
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

theorem sharpGatesPosDIF_eq (plI puI vlI s0I s1I : DInterval) (o0S o1S dS : SInt) :
    sharpGatesPosDIF sigma10DI plI puI vlI s0I s1I o0S o1S dS =
      sharpGatesPosDI plI puI vlI s0I s1I o0S o1S dS := rfl

def sharpBinLoRaw (ss plLo puHi : DInterval) : SInt :=
  let one := DInterval.ofNat 1
  let coBin : Coeffs5DI :=
    ⟨DInterval.zero,
     DInterval.sub ss one,
     DInterval.sub (DInterval.neg (DInterval.mulNat 3 ss)) (DInterval.ofNat 3),
     DInterval.add (DInterval.mulNat 4 ss) (DInterval.ofNat 10),
     DInterval.sub (DInterval.neg (DInterval.mulNat 2 ss)) (DInterval.ofNat 6)⟩
  (bernstein4BoundsDI coBin plLo puHi).1

def sharpLowerPrepDIF (sigma10F : DInterval) (binLo : SInt) (h3HiOpt : Option DInterval)
    (plI puI vlI s0I s1I : DInterval) (a0Floor a1Floor o0S o1S : SInt) : Option SInt :=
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
    let ss : DInterval := ⟨sigma10F.lo, sigma10F.lo⟩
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
      let raw := DInterval.add
        (DInterval.add
          (DInterval.add ⟨binLo, binLo⟩
            (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨inw, inw⟩))
          (DInterval.mul plLo
            (DInterval.add (DInterval.mul s1l c1) (DInterval.mul (DInterval.sub ss one) ⟨r1S, r1S⟩))))
        (DInterval.mul qLo
          (DInterval.add (DInterval.mul s0l c0) (DInterval.mul (DInterval.add ss one) ⟨r0S, r0S⟩)))
      let rawPosS := SInt.maxZero raw.lo
      match h3HiOpt with
      | none => none
      | some h3Hi =>
        let h3Pt : DInterval := ⟨h3Hi.hi, h3Hi.hi⟩
        if h3Pt.posGuard then
          forceOptSInt (some (DInterval.divPos ⟨rawPosS, rawPosS⟩ h3Pt).lo)
        else none
    else none

theorem sharpLowerPrepDIF_eq (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0Floor a1Floor o0S o1S : SInt) :
    sharpLowerPrepDIF sigma10DI
        (sharpBinLoRaw ⟨sigma10DI.lo, sigma10DI.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩)
        (DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3))
        plI puI vlI s0I s1I a0Floor a1Floor o0S o1S =
      sharpLowerDI plI puI vlI vhI sI s0I s1I a0Floor a1Floor o0S o1S := by
  unfold sharpLowerPrepDIF sharpLowerDI sharpBinLoRaw
  simp only [forceOptSInt_eq]
  convert rfl

def applyMonoSharpCutsAuxF (sigma10F : DInterval) (binLo : SInt) (h3HiOpt : Option DInterval)
    (plI puI vlI s0I s1I : DInterval)
    (a0l l1 o0S o1S dCap : SInt) : SInt → SInt → List (Bool × SInt) → Option (SInt × SInt)
  | a0Cur, a1Cur, [] => some (a0Cur, a1Cur)
  | a0Cur, a1Cur, (isA1, mid) :: rest =>
    if isA1 then
      if SInt.ble l1 mid && SInt.ble mid a1Cur then
        match sharpLowerPrepDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l mid o0S o1S with
        | none => none
        | some vSl =>
          if SInt.blt dCap vSl then
            applyMonoSharpCutsAuxF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l l1 o0S o1S dCap a0Cur mid rest
          else none
      else none
    else
      if SInt.ble a0l mid && SInt.ble mid a0Cur then
        match sharpLowerPrepDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I mid SInt.zero o0S o1S with
        | none => none
        | some vSl =>
          if SInt.blt dCap vSl then
            applyMonoSharpCutsAuxF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l l1 o0S o1S dCap mid a1Cur rest
          else none
      else none

private theorem applyMonoSharpCutsAuxF_eq (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 o0S o1S dCap : SInt) :
    ∀ (cuts : List (Bool × SInt)) (a0Cur a1Cur : SInt),
      applyMonoSharpCutsAuxF sigma10DI
          (sharpBinLoRaw ⟨sigma10DI.lo, sigma10DI.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩)
          (DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3))
          plI puI vlI s0I s1I a0l l1 o0S o1S dCap a0Cur a1Cur cuts =
        applyMonoSharpCutsAux plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap a0Cur a1Cur cuts
  | [], _, _ => rfl
  | (isA1, mid) :: rest, a0Cur, a1Cur => by
    unfold applyMonoSharpCutsAuxF applyMonoSharpCutsAux
    simp only [sharpLowerPrepDIF_eq, applyMonoSharpCutsAuxF_eq plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap rest]
    convert rfl

def applyMonoSharpCutsDIF (sigma10F : DInterval) (binLo : SInt) (h3HiOpt : Option DInterval)
    (plI puI vlI s0I s1I : DInterval)
    (a0l l1 o0S o1S dS dCap a0Init a1Init : SInt)
    (cuts : List (Bool × SInt)) : Option (SInt × SInt) :=
  match cuts with
  | [] => some (a0Init, a1Init)
  | _ =>
    if sharpGatesPosDIF sigma10F plI puI vlI s0I s1I o0S o1S dS then
      applyMonoSharpCutsAuxF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l l1 o0S o1S dCap a0Init a1Init cuts
    else none

theorem applyMonoSharpCutsDIF_eq (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 o0S o1S dS dCap a0Init a1Init : SInt) (cuts : List (Bool × SInt)) :
    applyMonoSharpCutsDIF sigma10DI
        (sharpBinLoRaw ⟨sigma10DI.lo, sigma10DI.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩)
        (DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3))
        plI puI vlI s0I s1I a0l l1 o0S o1S dS dCap a0Init a1Init cuts =
      applyMonoSharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dS dCap a0Init a1Init cuts := by
  cases cuts <;> simp only [applyMonoSharpCutsDIF, applyMonoSharpCutsDI, sharpGatesPosDIF_eq, applyMonoSharpCutsAuxF_eq]

def boxSharpLowerPrepDIF (sigma10F : DInterval) (binLo : SInt) (h3HiOpt : Option DInterval)
    (plI puI vlI s0I s1I : DInterval) (l0 u0 l1 u1 d : SInt) : Option SInt :=
  match inwardMinDI l0 u0 l1 u1 d with
  | none => none
  | some fMin =>
    let one := DInterval.ofNat 1
    let ss : DInterval := ⟨sigma10F.lo, sigma10F.lo⟩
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
      let raw := DInterval.add
        (DInterval.add
          (DInterval.add ⟨binLo, binLo⟩
            (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨fMin, fMin⟩))
          (DInterval.mul plLo
            (DInterval.add (DInterval.mul s1l c1) (DInterval.mul (DInterval.sub ss one) r1))))
        (DInterval.mul qLo
          (DInterval.add (DInterval.mul s0l c0) (DInterval.mul (DInterval.add ss one) r0)))
      let rawPosS := SInt.maxZero raw.lo
      match h3HiOpt with
      | none => none
      | some h3Hi =>
        let h3Pt : DInterval := ⟨h3Hi.hi, h3Hi.hi⟩
        if h3Pt.posGuard then
          forceOptSInt (some (DInterval.divPos ⟨rawPosS, rawPosS⟩ h3Pt).lo)
        else none
    else none

theorem boxSharpLowerPrepDIF_eq (plI puI vlI vhI sI s0I s1I : DInterval)
    (l0 u0 l1 u1 d : SInt) :
    boxSharpLowerPrepDIF sigma10DI
        (sharpBinLoRaw ⟨sigma10DI.lo, sigma10DI.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩)
        (DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3))
        plI puI vlI s0I s1I l0 u0 l1 u1 d =
      boxSharpLowerDI plI puI vlI vhI sI s0I s1I l0 u0 l1 u1 d := by
  unfold boxSharpLowerPrepDIF boxSharpLowerDI sharpBinLoRaw
  simp only [forceOptSInt_eq]
  convert rfl

def applySharpCutsDIF (sigma10F : DInterval) (binLo : SInt) (h3HiOpt : Option DInterval)
    (plI puI vlI s0I s1I : DInterval)
    (a0l l1 d dCap : SInt) : SInt → SInt → List (Bool × SInt) → Option (SInt × SInt)
  | a0Cur, a1Cur, [] => some (a0Cur, a1Cur)
  | a0Cur, a1Cur, (isA1, mid) :: rest =>
    if isA1 then
      if SInt.ble l1 mid && SInt.ble mid a1Cur then
        match boxSharpLowerPrepDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l a0Cur mid a1Cur d with
        | none => none
        | some vBsl =>
          if SInt.blt dCap vBsl then
            applySharpCutsDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l l1 d dCap a0Cur mid rest
          else none
      else none
    else
      if SInt.ble a0l mid && SInt.ble mid a0Cur then
        match boxSharpLowerPrepDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I mid a0Cur l1 a1Cur d with
        | none => none
        | some vBsl =>
          if SInt.blt dCap vBsl then
            applySharpCutsDIF sigma10F binLo h3HiOpt plI puI vlI s0I s1I a0l l1 d dCap mid a1Cur rest
          else none
      else none

theorem applySharpCutsDIF_eq (plI puI vlI vhI sI s0I s1I : DInterval)
    (a0l l1 d dCap : SInt) :
    ∀ (cuts : List (Bool × SInt)) (a0Cur a1Cur : SInt),
      applySharpCutsDIF sigma10DI
          (sharpBinLoRaw ⟨sigma10DI.lo, sigma10DI.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩)
          (DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3))
          plI puI vlI s0I s1I a0l l1 d dCap a0Cur a1Cur cuts =
        applySharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 d dCap a0Cur a1Cur cuts
  | [], _, _ => rfl
  | (isA1, mid) :: rest, a0Cur, a1Cur => by
    unfold applySharpCutsDIF applySharpCutsDI
    simp only [boxSharpLowerPrepDIF_eq, applySharpCutsDIF_eq plI puI vlI vhI sI s0I s1I a0l l1 d dCap rest]
    convert rfl

def allocCoefLoDIF (plI puI alPt o0 o1 : DInterval) : Option SInt :=
  let one := DInterval.ofNat 1
  let oneSubPl := DInterval.sub one plI
  let oneSubPu := DInterval.sub one puI
  if !(o0.posGuard && o1.posGuard && plI.posGuard && puI.posGuard &&
       oneSubPl.posGuard && oneSubPu.posGuard &&
       SInt.ble SInt.zero alPt.lo && SInt.ble alPt.hi one.lo) then none
  else
    forceCountDI (DInterval.divPos (DInterval.sub one alPt) o0) fun a =>
      forceCountDI (DInterval.divPos alPt o1) fun b =>
        if SInt.ble (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨plI.lo, plI.lo⟩))).hi
                    (DInterval.mul a (DInterval.sq ⟨plI.lo, plI.lo⟩)).lo then
          forceOptSInt (some (DInterval.add (DInterval.divPos a oneSubPl) (DInterval.divPos b plI)).lo)
        else if SInt.ble (DInterval.mul a (DInterval.sq ⟨puI.hi, puI.hi⟩)).hi
                         (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨puI.hi, puI.hi⟩))).lo then
          forceOptSInt (some (DInterval.add (DInterval.divPos a oneSubPu) (DInterval.divPos b puI)).lo)
        else
          match sqrtCheckedF (DInterval.mul a b) with
          | none => none
          | some sr =>
            forceOptSInt (some (DInterval.add (DInterval.add a b) (DInterval.mulNat 2 ⟨sr.lo, sr.lo⟩)).lo)

private theorem allocCoefLoDIF_eq (plI puI alPt o0 o1 : DInterval) :
    allocCoefLoDIF plI puI alPt o0 o1 = allocCoefLoDI plI puI alPt o0 o1 := by
  unfold allocCoefLoDIF allocCoefLoDI
  simp only [forceCountDI_eq, forceOptSInt_eq, sqrtCheckedF_eq]
  convert rfl

def applyAllocCapDIF (spec : FiniteCountSpec) (plI puI alI ahI : DInterval) (loS hiS : SInt) :
    Option (Bool × SInt) :=
  if !spec.useAlloc then some (false, hiS)
  else
    forceCountDI (DInterval.ofURat spec.outer0) fun o0Cfg =>
      forceCountDI (DInterval.ofURat spec.outer1) fun o1Cfg =>
        forceCountDI (DInterval.ofURat spec.d0) fun d0I =>
          forceCountDI (DInterval.ofURat spec.lamMax) fun lamMaxI =>
            forceCountDI (DInterval.mulNat spec.n d0I) fun nD0 =>
              if !(lamMaxI.posGuard && nD0.posGuard) then none
              else
                match allocCoefLoDIF plI puI alI o0Cfg o1Cfg,
                      allocCoefLoDIF plI puI ahI o0Cfg o1Cfg with
                | some cL, some cH =>
                  let cMin := SInt.min cL cH
                  forceCountDI (DInterval.add (DInterval.invPos lamMaxI)
                    (DInterval.divPos ⟨cMin, cMin⟩ nD0)) fun allocDen =>
                    if allocDen.posGuard then
                      forceCountSInt (SInt.min hiS (DInterval.invPos allocDen).hi) fun hiNew =>
                        some (SInt.blt hiNew loS, hiNew)
                    else some (false, hiS)
                | _, _ => none

private theorem applyAllocCapDIF_eq (spec : FiniteCountSpec) (plI puI alI ahI : DInterval) (loS hiS : SInt) :
    applyAllocCapDIF spec plI puI alI ahI loS hiS = applyAllocCapDI spec plI puI alI ahI loS hiS := by
  unfold applyAllocCapDIF applyAllocCapDI
  simp only [forceCountDI_eq, forceCountSInt_eq, allocCoefLoDIF_eq]
  convert rfl

def stage1ContractDIF (spec : FiniteCountSpec)
    (plI puI pI vlI vhI alI0 ahI0 alphaI0 : DInterval) (loS0 hiS0 : SInt) : Stage1ContractOut :=
  let one := DInterval.ofNat 1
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
    match applyAllocCapDIF spec plI puI alI0 ahI0 loS0 hiS1 with
    | none => .fail
    | some (true, _) => .emptyAlloc
    | some (false, hiS2) =>
      match spec.betaOpt with
      | none => .ok loS0 hiS2 alI0 ahI0 alphaI0
      | some (bLo, bHi) =>
        forceCountDI (DInterval.ofSRat bLo) fun blI =>
          forceCountDI (DInterval.ofSRat bHi) fun bhI =>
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
                  forceCountDI (DInterval.divNat ⟨loS2, hiS2⟩ spec.n) fun sCur =>
                    forceCountDI (DInterval.mulNat 2 sCur) fun twoSCur =>
                      if !twoSCur.posGuard then .ok loS2 hiS2 alI0 ahI0 alphaI0
                      else
                        let vCur : DInterval := ⟨vlI.lo, vhI.hi⟩
                        let bCur : DInterval := ⟨blI.lo, bhI.hi⟩
                        forceCountDI (DInterval.divPos
                          (DInterval.add
                            (DInterval.sub (DInterval.mul bCur (DInterval.add vCur sCur))
                              (DInterval.mul vCur (DInterval.sub one (DInterval.mulNat 2 pI))))
                            sCur)
                          twoSCur) fun poss =>
                          let alLoNew := SInt.max alI0.lo poss.lo
                          let ahHiNew := SInt.min ahI0.hi poss.hi
                          if SInt.blt ahHiNew alLoNew then .emptyBetaAlpha
                          else
                            let alINew : DInterval := ⟨alLoNew, SInt.max alLoNew (SInt.min ahHiNew alI0.hi)⟩
                            let ahINew : DInterval := ⟨SInt.min ahHiNew (SInt.max alLoNew ahI0.lo), ahHiNew⟩
                            let alphaINew : DInterval := ⟨alLoNew, ahHiNew⟩
                            match applyAllocCapDIF spec plI puI alINew ahINew loS2 hiS2 with
                            | none => .fail
                            | some (true, _) => .emptyAlloc
                            | some (false, hiS3) => .ok loS2 hiS3 alINew ahINew alphaINew
                else
                  .ok loS2 hiS2 alI0 ahI0 alphaI0

theorem stage1ContractDIF_eq (spec : FiniteCountSpec)
    (plI puI pI vlI vhI alI0 ahI0 alphaI0 : DInterval) (loS0 hiS0 : SInt) :
    stage1ContractDIF spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS0 =
      stage1ContractDI spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loS0 hiS0 := by
  unfold stage1ContractDIF stage1ContractDI
  simp only [forceCountDI_eq, applyAllocCapDIF_eq]
  convert rfl

/-- Strict Stage 4 mode dispatch reusing pre-forced `sqrtNOpt`, `quarticKF`, and `sigma10F`. -/
def checkFiniteLeafStage4ModeDIF (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (spec : FiniteCountSpec) (k : Nat) (mode : FiniteLeafMode)
    (plI puI vlLo vhHi _sI ulI uhI s0 s1 vInt o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
     bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  let rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  let h3LoPt : DInterval := ⟨h3Lo, h3Lo⟩
  match sqrtNOpt with
  | none => false
  | some sqrtND =>
    if !(rhoLoPt.posGuard && h3LoPt.posGuard && sqrtND.posGuard) then false
    else
      let sqNHi : DInterval := ⟨sqrtND.hi, sqrtND.hi⟩
      forceCountSInt (DInterval.divPos sqNHi rhoLoPt).hi fun multHiS =>
        forceCountDI (DInterval.ofURat spec.scoreCap) fun capDI =>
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
            if !(Nat.ble 1 aa20 && quarticKF.posGuard) then false
            else
              forceCountDI (DInterval.ofURat ⟨aa20, 20⟩) fun aa =>
                forceCountDI (DInterval.mul quarticKF (fastPowDI aa 4)) fun denomQ =>
                  if !denomQ.posGuard then false
                  else
                    match boundedCubicLoDIF s0 o0S, cubicUpperHiDIF s0 a0S,
                          boundedCubicLoDIF s1 a1S, cubicUpperHiDIF s1 o1S with
                    | some xlS, some xhS, some ylS, some yhS =>
                      if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
                      else
                        forceCoeffs5SIntCPS (buildLeafQuarticBaseBNDIF n k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS) fun baseB =>
                          let maxCoupled := evalCoupledBernsteinNHi n k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                            [] baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ ⟨[], [], [], [], []⟩
                          let maxPos := SInt.maxZero maxCoupled
                          let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
                          SInt.ble scS capDI.lo
                    | _, _, _, _ => false
          | .ownSingle bIdx =>
            match ownCdfSingleNDIF n k bIdx uhI s0 s1 o1S a0S a1S with
            | none => false
            | some upB => checkUpperS (SInt.min cheapS upB)
          | .emptyJointCubics ws =>
            match boundedCubicLoDIF s0 o0S, cubicUpperHiDIF s0 a0S,
                  boundedCubicLoDIF s1 a1S, cubicUpperHiDIF s1 o1S with
            | some xlS, some xhS, some ylS, some yhS =>
              if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
              else
                let (planesRaw, _) := buildGeneralLeafPlanesDIF sigma10F spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
                  h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
                forceListCPS forcePlaneCPS planesRaw fun planes =>
                  checkDualEmptyDI ⟨xlS, xhS⟩ ⟨ylS, yhS⟩ planes ws
            | _, _, _, _ => false
          | .coupled aa20 dw =>
            if !(Nat.ble 1 aa20 && quarticKF.posGuard) then false
            else
              forceCountDI (DInterval.ofURat ⟨aa20, 20⟩) fun aa =>
                forceCountDI (DInterval.mul quarticKF (fastPowDI aa 4)) fun denomQ =>
                  if !denomQ.posGuard then false
                  else
                    match boundedCubicLoDIF s0 o0S, cubicUpperHiDIF s0 a0S,
                          boundedCubicLoDIF s1 a1S, cubicUpperHiDIF s1 o1S with
                    | some xlS, some xhS, some ylS, some yhS =>
                      if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
                      else
                        let m0Box : DInterval := ⟨xlS, xhS⟩
                        let m1Box : DInterval := ⟨ylS, yhS⟩
                        let (planesRaw, _) := buildGeneralLeafPlanesDIF sigma10F spec.rhoHi plI puI vlLo vhHi s0 s1 o0 o1
                          h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
                        forceListCPS forcePlaneCPS planesRaw fun planes =>
                          forceCoeffs5SIntCPS (buildLeafQuarticBaseBNDIF n k ulI uhI s0 s1 vInt aa denomQ
                            o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS) fun baseB =>
                            let maxCoupled := evalCoupledBernsteinNHi n k m0Box m1Box
                              planes baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ dw
                            let maxPos := SInt.maxZero maxCoupled
                            let scS := (DInterval.mul ⟨multHiS, multHiS⟩ ⟨maxPos, maxPos⟩).hi
                            SInt.ble scS capDI.lo
                    | _, _, _, _ => false
          | .normalized aa20 p1 p2 =>
            if !(Nat.ble 1 aa20 && quarticKF.posGuard) then false
            else
              forceCountDI (DInterval.ofURat ⟨aa20, 20⟩) fun aa =>
                forceCountDI (DInterval.mul quarticKF (fastPowDI aa 4)) fun denomQ =>
                  if !denomQ.posGuard then false
                  else
                    match boundedCubicLoDIF s0 o0S, cubicUpperHiDIF s0 a0S,
                          boundedCubicLoDIF s1 a1S, cubicUpperHiDIF s1 o1S with
                    | some xlS, some xhS, some ylS, some yhS =>
                      if !(SInt.ble xlS xhS && SInt.ble ylS yhS) then false
                      else
                        let m0Box : DInterval := ⟨xlS, xhS⟩
                        let m1Box : DInterval := ⟨ylS, yhS⟩
                        let (planesRaw, offsetLoS) := buildGeneralLeafPlanesDIF sigma10F spec.rhoHi plI puI vlLo vhHi
                          s0 s1 o0 o1 h3HiPt rhoLoPt h3LoPt a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS
                        forceListCPS forcePlaneCPS planesRaw fun planes =>
                          forceCoeffs5SIntCPS (buildLeafQuarticBaseBNDIF n k ulI uhI s0 s1 vInt aa denomQ
                            o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS) fun baseB =>
                            forceCountDI (DInterval.divNat (DInterval.add plI puI) 2) fun pmI =>
                              forceCountDI (DInterval.neg (DInterval.sub one pmI)) fun cxRho =>
                                let cyRho := pmI
                                forceCountSInt offsetLoS fun offsetLoSF =>
                                  forceCountDI (DInterval.sub (DInterval.mul h3HiPt rhoLoPt)
                                    ⟨offsetLoSF, offsetLoSF⟩) fun swI =>
                                    forceListCPS forcePlaneCPS
                                      (planes ++ [(cxRho, cyRho, ⟨swI.hi, swI.hi⟩)]) fun planesP1 =>
                                      forceListCPS forcePlaneCPS
                                        (planes ++ [(DInterval.neg cxRho, DInterval.neg cyRho,
                                          ⟨SInt.negate swI.lo, SInt.negate swI.lo⟩)]) fun planesP2 =>
                                        forceCountDI (DInterval.invPos h3HiPt) fun invH3 =>
                                          forceCountDI (DInterval.mul ⟨capDI.lo, capDI.lo⟩
                                            ⟨invH3.lo, invH3.lo⟩) fun cDen =>
                                            let ok1 := match p1 with
                                              | .empty ws => checkDualEmptyDI m0Box m1Box planesP1 ws
                                              | .active dw =>
                                                checkNormPieceN n k false m0Box m1Box planesP1
                                                  baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                                                  sqNHi capDI rhoLoS offsetLoSF cDen cxRho cyRho dw
                                            let ok2 := match p2 with
                                              | .empty ws => checkDualEmptyDI m0Box m1Box planesP2 ws
                                              | .active dw =>
                                                checkNormPieceN n k true m0Box m1Box planesP2
                                                  baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
                                                  sqNHi capDI rhoLoS offsetLoSF cDen cxRho cyRho dw
                                            ok1 && ok2
                    | _, _, _, _ => false
          | _ => false

theorem checkFiniteLeafStage4ModeDIF_eq (spec : FiniteCountSpec) (k : Nat)
    (mode : FiniteLeafMode)
    (plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
     bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt) :
    checkFiniteLeafStage4ModeDIF (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        spec k mode plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
        bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS =
      checkFiniteLeafStage4ModeDI spec k mode
        plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
        bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS := by
  unfold checkFiniteLeafStage4ModeDIF checkFiniteLeafStage4ModeDI
  simp only [forceCountSInt_eq, forceCountDI_eq, fastPowDI_eq,
    boundedCubicLoDIF_eq, cubicUpperHiDIF_eq, buildLeafQuarticBaseBNDIF_eq, buildGeneralLeafPlanesDIF_eq,
    forceCoeffs5SIntCPS_eq, forceListCPS_eq forcePlaneCPS forcePlaneCPS_eq, ownCdfSingleNDIF_eq]
  convert rfl

def checkFiniteLeafStage4DIF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  forceCountDI (DInterval.mulNat n vlLo) fun nVl =>
    forceCountDI (DInterval.mulNat n vhHi) fun nVh =>
      let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
      if !nV.posGuard then false
      else
        forceCountDI (DInterval.mul lamI
          (DInterval.add one
            (DInterval.divPos
              (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat n pI))
                (DInterval.sub alphaI pI)) nV))) fun vRaw =>
          let vLo := SInt.maxZero vRaw.lo
          let vHi := vRaw.hi
          forceCountDI (DInterval.add (DInterval.mulNat (Nat.sub n k) s0)
            (DInterval.mulNat k s1)) fun vSum =>
            match mode with
            | .emptyVarId =>
              SInt.blt vHi vSum.lo || SInt.blt vSum.hi vLo
            | _ =>
              if !(SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) then false
              else
                forceCountDI ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩ fun vInt =>
                  forceCountSInt (getMassBoundsCached pCache n pL pU k).1 fun bkLo =>
                    forceCountSInt (getCumHiCached pCache n pL pU plI k) fun cumBkHi =>
                      forceCountDI (DInterval.sub one ⟨puI.hi, puI.hi⟩) fun qLo =>
                        let plLo : DInterval := ⟨plI.lo, plI.lo⟩
                        let a1Pt : DInterval := ⟨a1S, a1S⟩
                        let cheapRaw : SInt :=
                          if SInt.blt uhI.hi SInt.zero then
                            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
                            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
                            let chCant := if denCh.posGuard then (DInterval.divPos vMaxPt denCh).hi else one.lo
                            let chMgf := ownMgfUpperNDIF n k hiI qLo plLo o0 a1Pt alI ahI uhI
                            SInt.min chCant chMgf
                          else one.lo
                        forceCountSInt cheapRaw fun cheapS =>
                          forceCountDI (DInterval.sub (DInterval.add (DInterval.ofNat k) ulI)
                            (DInterval.mulNat n puI)) fun numNorm =>
                            let denNormRaw : DInterval :=
                              if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
                              else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
                              else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
                            forceCountDI denNormRaw fun denNorm =>
                              match incomingPerCountNDIF phi0F expTbl pCache n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
                                      ulI uhI s0 s1 o0 a1Pt nVl nVh,
                                    normalLowerAnyDIF phi0F numNorm denNorm,
                                    centeredBinomGaussNDIF phi0F pCache n k pL pU plI puI pI loI hiI ulI nVl nVh with
                              | some (incS, incLeftS, incLipS, gaussLipS), some normLoS, some centHiS =>
                                checkFiniteLeafStage4ModeDIF sqrtNOpt quarticKF sigma10F spec k mode
                                  plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
                                  a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
                                  bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
                              | _, _, _ => false

private theorem checkFiniteLeafStage4DIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat)
    (mode : FiniteLeafMode)
    (pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) :
    checkFiniteLeafStage4DIF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS =
      checkFiniteLeafStage4DI spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS := by
  unfold checkFiniteLeafStage4DIF checkFiniteLeafStage4DI
  simp only [forceCountDI_eq, forceCountSInt_eq, getMassBoundsCached_eq hpc, getCumHiCached_eq hpc,
    ownMgfUpperNDIF_eq, incomingPerCountNDIF_eq hexp hpc, normalLowerAnyDIF_eq,
    centeredBinomGaussNDIF_eq hpc, checkFiniteLeafStage4ModeDIF_eq]
  convert rfl

def checkFiniteLeafStage3DIF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  forceCountSInt (SInt.min (DInterval.ofURat spec.outer0).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi)
    fun o0S =>
    forceCountSInt (SInt.min (DInterval.ofURat spec.outer1).hi
      (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHi, srHi⟩)
        (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi) fun o1S =>
      let o0 : DInterval := ⟨o0S, o0S⟩
      let o1 : DInterval := ⟨o1S, o1S⟩
      forceCountDI (DInterval.sub one pI) fun oneSubP =>
        forceCountDI (DInterval.ofURat spec.rhoLo) fun rlI =>
          forceCountDI (DInterval.ofURat spec.rhoHi) fun rhI =>
            forceCountDI (DInterval.ofURat spec.lamMax) fun lamMaxI =>
              forceCountDI (DInterval.ofURat spec.d0) fun d0I =>
                forceCountDI (DInterval.ofURat spec.gCharge) fun gChI =>
                  if !(o0.posGuard && o1.posGuard && pI.posGuard && oneSubP.posGuard &&
                       lamMaxI.posGuard && gChI.posGuard) then false
                  else
                    let loPt : DInterval := ⟨loI.lo, loI.lo⟩
                    forceCountSInt (DInterval.sub
                      (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
                      (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi fun budgetHi =>
                      match cert.mode with
                      | .emptyPhaseResource => SInt.blt budgetHi SInt.zero
                      | _ =>
                        if !SInt.ble SInt.zero budgetHi then false
                        else
                          let dAffS := (DInterval.mul d0I
                            (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
                          let dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
                          forceCountSInt (SInt.min dAffS dBudS) fun dS =>
                            if SInt.blt dS SInt.zero then
                              match cert.mode with
                              | .emptySupportVar => true
                              | _ => false
                            else
                              forceCountDI (DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI))
                                oneSubP) fun s0Init =>
                                forceCountDI (DInterval.divPos (DInterval.mul sI alphaI) pI) fun s1Init =>
                                  forceCountSInt (DInterval.sub ⟨puI.hi, puI.hi⟩
                                    (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLo, srLo⟩)).hi fun sign0S =>
                                    forceCountSInt (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
                                      (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLo, srLo⟩)).hi fun sign1S =>
                                      forceCountSInt (SInt.max (DInterval.ofURat b.a0L).lo
                                        (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo) fun a0lS =>
                                        forceCountSInt (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo fun l1S =>
                                          forceCountSInt (SInt.min (SInt.min (DInterval.ofURat b.a0U).hi
                                            (SInt.sub dS l1S)) sign0S) fun a0hS =>
                                            forceCountSInt (SInt.min (SInt.sub dS a0lS) sign1S) fun a1InitS =>
                                              if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then
                                                match cert.mode with
                                                | .emptySupportVar => true
                                                | _ => false
                                              else
                                                forceCountSInt (SInt.min s0Init.hi
                                                  (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi) fun s0Hi1 =>
                                                  forceCountSInt (SInt.min s1Init.hi
                                                    (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi) fun s1Hi1 =>
                                                    if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then
                                                      match cert.mode with
                                                      | .emptySupportVar => true
                                                      | _ => false
                                                    else if !(SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) then false
                                                    else
                                                      let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
                                                      let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
                                                      let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                                                      let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                                                      forceCountSInt (sharpBinLoRaw ⟨sigma10F.lo, sigma10F.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩) fun sharpBinLo =>
                                                        forceOptDICPS (sqrtCheckedF (fastPowDI (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3)) fun h3HiOpt =>
                                                          match cert.mode with
                                                          | .emptySharpGap =>
                                                            if sharpGatesPosDIF sigma10F plI puI vlI s0Mid s1Mid o0S o1S dS then
                                                              match sharpLowerPrepDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid a0lS SInt.zero o0S o1S with
                                                              | some vSl => SInt.blt dCapS vSl
                                                              | none => false
                                                            else false
                                                          | _ =>
                                                            match applyMonoSharpCutsDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                    a0lS l1S o0S o1S dS dCapS a0hS a1InitS cert.monoCuts with
                                                            | none => false
                                                            | some (a0MonoS, a1MonoS) =>
                                                              forceCountSInt a0MonoS fun a0MonoF =>
                                                                forceCountSInt a1MonoS fun a1MonoF =>
                                                                  match applySharpCutsDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                          a0lS l1S dS dCapS a0MonoF a1MonoF cert.sharpCuts with
                                                                  | none => false
                                                                  | some (a0S, a1S) =>
                                                                    forceCountSInt a0S fun a0SF =>
                                                                      forceCountSInt a1S fun a1SF =>
                                                                        match cert.mode with
                                                                        | .emptySharpBox =>
                                                                          match boxSharpLowerPrepDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                                  a0lS a0SF l1S a1SF dS with
                                                                          | some vBsl => SInt.blt dCapS vBsl
                                                                          | none => false
                                                                        | _ =>
                                                                          let a0Pt : DInterval := ⟨a0SF, a0SF⟩
                                                                          let a1Pt : DInterval := ⟨a1SF, a1SF⟩
                                                                          forceCountSInt (SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi) fun s0Hi2 =>
                                                                            forceCountSInt (SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi) fun s1Hi2 =>
                                                                              if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2) then
                                                                                match cert.mode with
                                                                                | .emptySupportVar => true
                                                                                | _ => false
                                                                              else
                                                                                let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
                                                                                let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
                                                                                match boundedCubicLoDIF s0 a0SF,
                                                                                      boundedCubicLoDIF s1 a1SF,
                                                                                      cubicUpperHiDIF s0 o0S,
                                                                                      cubicUpperHiDIF s1 o1S,
                                                                                      h3HiOpt,
                                                                                      sqrtCheckedF
                                                                                        (fastPowDI (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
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
                                                                                    forceCountSInt (SInt.max rlI.lo
                                                                                      (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo) fun rhoLoS =>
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
                                                                                      forceCountSInt (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi fun rhoLawHiS =>
                                                                                        match cert.mode with
                                                                                        | .emptyRhoUpper =>
                                                                                          SInt.blt rawHi.hi SInt.zero || SInt.blt rhoLawHiS rlI.lo
                                                                                        | .emptyRhoBranch =>
                                                                                          SInt.blt (SInt.min rhI.hi rhoLawHiS) rhoLoS
                                                                                        | _ =>
                                                                                          checkFiniteLeafStage4DIF phi0F sqrtNOpt quarticKF sigma10F
                                                                                            expTbl pCache spec k b.pL b.pU cert.mode
                                                                                            plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI
                                                                                            sI s0 s1 o0 o1 a0lS a0SF a1SF o0S o1S dS dCapS h3Hi h3Lo
                                                                                            rhoLoS c0uS c1uS
                                                                                | _, _, _, _, _, _ => false

private theorem checkFiniteLeafStage3DIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (spec : FiniteCountSpec) (k : Nat)
    (b : Box5Shift) (cert : FiniteLeafCert)
    (pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) :
    checkFiniteLeafStage3DIF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS =
      checkFiniteLeafStage3DI spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS := by
  unfold checkFiniteLeafStage3DIF checkFiniteLeafStage3DI
  simp only [forceCountSInt_eq, forceCountDI_eq, forceOptDICPS_eq, sqrtCheckedF_eq, fastPowDI_eq,
    sharpGatesPosDIF_eq, sharpLowerPrepDIF_eq, applyMonoSharpCutsDIF_eq, applySharpCutsDIF_eq,
    boxSharpLowerPrepDIF_eq, boundedCubicLoDIF_eq, cubicUpperHiDIF_eq,
    checkFiniteLeafStage4DIF_eq hexp hpc]
  convert rfl

def checkFiniteLeafDIF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(specValid && Nat.ble k spec.n && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    forceCountDI (DInterval.ofURat b.pL) fun plI =>
      forceCountDI (DInterval.ofURat b.pU) fun puI =>
        forceCountDI (DInterval.hullURat b.pL b.pU) fun pI =>
          forceCountDI (DInterval.mul plI (DInterval.sub one plI)) fun vLeft =>
            forceCountDI (DInterval.mul puI (DInterval.sub one puI)) fun vRight =>
              forceCountDI ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩ fun vlI =>
                let vhRaw : DInterval :=
                  if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
                  else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
                        SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
                forceCountDI vhRaw fun vhI =>
                  forceCountDI (DInterval.ofURat b.lamL) fun loI0 =>
                    forceCountDI (DInterval.ofURat b.lamU) fun hiI0 =>
                      forceCountDI (DInterval.ofURat b.alL) fun alI0 =>
                        forceCountDI (DInterval.ofURat b.alU) fun ahI0 =>
                          forceCountDI (DInterval.hullURat b.alL b.alU) fun alphaI0 =>
                            match stage1ContractDIF spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loI0.lo hiI0.hi with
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
                              forceCountSInt loS fun loSF =>
                                forceCountSInt hiS fun hiSF =>
                                  forceCountDI alI fun alIF =>
                                    forceCountDI ahI fun ahIF =>
                                      forceCountDI alphaI fun alphaIF =>
                                        if !SInt.ble SInt.zero loSF || !SInt.ble loSF hiSF then false
                                        else
                                          forceCountDI ⟨loSF, SInt.max loSF (SInt.min hiSF loI0.hi)⟩ fun loI =>
                                            forceCountDI ⟨SInt.min hiSF (SInt.max loSF hiI0.lo), hiSF⟩ fun hiI =>
                                              let lamI : DInterval := ⟨loSF, hiSF⟩
                                              forceCountDI (DInterval.divNat lamI spec.n) fun sI =>
                                                forceCountDI (DInterval.ofSRat uL) fun ulI =>
                                                  forceCountDI (DInterval.ofSRat uU) fun uhI =>
                                                    match sqrtCheckedF (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩),
                                                          sqrtCheckedF (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
                                                    | some srLoD, some srHiD =>
                                                      let srLo := srLoD.lo
                                                      let srHi := srHiD.hi
                                                      if !SInt.ble ulI.lo uhI.hi then false
                                                      else
                                                        let sr : DInterval := ⟨srLo, srHi⟩
                                                        if !sr.posGuard then false
                                                        else
                                                          forceCountDI (DInterval.divPos
                                                            (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                                                              (DInterval.mulNat spec.n pI)) sr) fun hRaw =>
                                                            let hmHi := (DInterval.ofURat spec.hMinus).hi
                                                            let hpHi := (DInterval.ofURat spec.hPlus).hi
                                                            forceCountSInt (SInt.max hRaw.lo (SInt.negate hmHi)) fun hlS =>
                                                              forceCountSInt (SInt.min hRaw.hi hpHi) fun hhS =>
                                                                match cert.mode with
                                                                | .emptyPhase => SInt.blt hhS hlS
                                                                | _ =>
                                                                  if !SInt.ble hlS hhS then false
                                                                  else
                                                                    match forceOptSInt (quadraticCapFiniteDI spec.n spec.dCap spec.quads ⟨hlS, hhS⟩) with
                                                                    | none => false
                                                                    | some dCapS =>
                                                                      match cert.mode with
                                                                      | .emptyNegBudget => SInt.blt dCapS SInt.zero
                                                                      | _ =>
                                                                        if !SInt.ble SInt.zero dCapS then false
                                                                        else
                                                                          checkFiniteLeafStage3DIF phi0F sqrtNOpt quarticKF sigma10F
                                                                            expTbl pCache spec k b cert
                                                                            plI puI pI vlI vhI loI hiI lamI alIF ahIF alphaIF ulI uhI sI
                                                                            srLo srHi dCapS
                                                    | _, _ => false

private theorem checkFiniteLeafDIF_eq {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (spec : FiniteCountSpec) (k : Nat)
    (b : Box5Shift) (cert : FiniteLeafCert) :
    checkFiniteLeafDIF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec.valid spec k b cert =
      checkFiniteLeafDI spec k b cert := by
  unfold checkFiniteLeafDIF checkFiniteLeafDI
  simp only [forceCountDI_eq, forceCountSInt_eq, stage1ContractDIF_eq, sqrtCheckedF_eq,
    forceOptSInt_eq, checkFiniteLeafStage3DIF_eq hexp hpc]
  convert rfl

def checkFiniteTreeAuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) :
    FiniteCountTree → Bool
  | .leaf cert =>
    forceCountBool (checkFiniteLeafDIF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k curBox cert) id
  | .split axis left right =>
    match splitBox5ShiftMidF curBox axis with
    | none => false
    | some (lBox, rBox) =>
      if Nat.beq axis 0 then
        forceProbSlabCacheCPS (buildProbSlabCache spec.n lBox.pL lBox.pU) fun lCache =>
          forceCountBool (checkFiniteTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl lCache specValid spec k lBox left) fun okL =>
            if okL then
              forceProbSlabCacheCPS (buildProbSlabCache spec.n rBox.pL rBox.pU) fun rCache =>
                checkFiniteTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rCache specValid spec k rBox right
            else false
      else
        forceCountBool (checkFiniteTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k lBox left) fun okL =>
          if okL then
            checkFiniteTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k rBox right
          else false

private theorem checkFiniteTreeAuxF_eq {expTbl : List (Option DInterval)}
    (hexp : ExpNegTblValid expTbl) (spec : FiniteCountSpec) (k : Nat) :
    ∀ (t : FiniteCountTree) (curBox : Box5Shift) (pCache : ProbSlabCache),
      pCache.Valid →
      checkFiniteTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
          expTbl pCache spec.valid spec k curBox t =
        checkFiniteTreeAux spec k curBox t
  | .leaf cert, curBox, pCache, hpc => by
    unfold checkFiniteTreeAuxF checkFiniteTreeAux
    simp [checkFiniteLeafDIF_eq hexp hpc]
  | .split axis left right, curBox, pCache, hpc => by
    unfold checkFiniteTreeAuxF checkFiniteTreeAux
    rw [splitBox5ShiftMidF_eq]
    cases splitBox5ShiftMid curBox axis with
    | none => rfl
    | some pair =>
      rcases pair with ⟨lBox, rBox⟩
      cases Nat.beq axis 0 with
      | false =>
        simp [checkFiniteTreeAuxF_eq hexp spec k left lBox pCache hpc,
          checkFiniteTreeAuxF_eq hexp spec k right rBox pCache hpc]
      | true =>
        simp only [forceProbSlabCacheCPS_eq]
        simp [checkFiniteTreeAuxF_eq hexp spec k left lBox _ (buildProbSlabCache_valid _ _ _),
          checkFiniteTreeAuxF_eq hexp spec k right rBox _ (buildProbSlabCache_valid _ _ _)]

def checkFiniteRootsAuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (rootCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    Nat → List FiniteCountTree → Bool
  | k, [] => Nat.beq k (Nat.add spec.n 1)
  | k, t :: ts =>
    if Nat.ble k spec.n then
      forceCountBool (checkFiniteTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache specValid spec k rootBox t) fun ok =>
        if ok then
          forceCountNat (Nat.add k 1) fun k1 =>
            checkFiniteRootsAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache specValid spec rootBox k1 ts
        else false
    else false

private theorem checkFiniteRootsAuxF_eq {expTbl : List (Option DInterval)} {rootCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hrc : rootCache.Valid)
    (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    ∀ (ts : List FiniteCountTree) (k : Nat),
      checkFiniteRootsAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
          expTbl rootCache spec.valid spec rootBox k ts =
        checkFiniteRootsAux spec rootBox k ts
  | [], _ => rfl
  | t :: ts, k => by
    unfold checkFiniteRootsAuxF checkFiniteRootsAux
    simp only [forceCountBool_eq, forceCountNat_eq, checkFiniteTreeAuxF_eq hexp _ _ _ _ _ hrc,
      checkFiniteRootsAuxF_eq hexp hrc spec rootBox ts]

/-- Evaluates a single subtree `(k, curBox, t)` using the pre-forced global constants and a
supplied `sqrtNOpt` and `pCache` (enabling `≤ 100`-leaf chunked kernel theorems). -/
def checkFiniteSubtreeFast (sqrtNOpt : Option DInterval) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) (t : FiniteCountTree) : Bool :=
  checkFiniteTreeAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
    globalExpNegTbl pCache true spec k curBox t

/-- Subtree composition along any non-probability axis (`axis ≠ 0`). -/
theorem checkFiniteSubtreeFast_split_non0 {sqrtNOpt : Option DInterval} {pCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {axis : Nat} {left right : FiniteCountTree}
    (hax : Nat.beq axis 0 = false)
    (hsp : splitBox5ShiftMidF curBox axis = some (lBox, rBox))
    (hL : checkFiniteSubtreeFast sqrtNOpt pCache spec k lBox left = true)
    (hR : checkFiniteSubtreeFast sqrtNOpt pCache spec k rBox right = true) :
    checkFiniteSubtreeFast sqrtNOpt pCache spec k curBox (.split axis left right) = true := by
  unfold checkFiniteSubtreeFast at *
  unfold checkFiniteTreeAuxF
  rw [hsp, hax]
  simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq, hL, hR]

/-- Subtree composition along the probability axis (`axis = 0`) with pre-evaluated child caches. -/
theorem checkFiniteSubtreeFast_split_ax0 {sqrtNOpt : Option DInterval}
    {pCache lCache rCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {left right : FiniteCountTree}
    (hsp : splitBox5ShiftMidF curBox 0 = some (lBox, rBox))
    (hlc : lCache = buildProbSlabCache spec.n lBox.pL lBox.pU)
    (hrc : rCache = buildProbSlabCache spec.n rBox.pL rBox.pU)
    (hL : checkFiniteSubtreeFast sqrtNOpt lCache spec k lBox left = true)
    (hR : checkFiniteSubtreeFast sqrtNOpt rCache spec k rBox right = true) :
    checkFiniteSubtreeFast sqrtNOpt pCache spec k curBox (.split 0 left right) = true := by
  unfold checkFiniteSubtreeFast at *
  unfold checkFiniteTreeAuxF
  rw [hsp]
  change (if true then _ else _) = true
  simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq, ← hlc, ← hrc, hL, hR]

/-- Root-list step lemma for assembling `checkFiniteRootsAuxF` from individual root theorems. -/
theorem checkFiniteRootsFast_cons {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    {spec : FiniteCountSpec} {rootBox : Box5Shift} {k k1 : Nat}
    {t : FiniteCountTree} {ts : List FiniteCountTree}
    (hle : Nat.ble k spec.n = true)
    (hk1 : Nat.add k 1 = k1)
    (ht : checkFiniteSubtreeFast sqrtNOpt rootCache spec k rootBox t = true)
    (hts : checkFiniteRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k1 ts = true) :
    checkFiniteRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k (t :: ts) = true := by
  unfold checkFiniteRootsAuxF
  unfold checkFiniteSubtreeFast at ht
  simp only [hle, ↓reduceIte, forceCountBool_eq, ht, forceCountNat_eq, hk1, hts]

/-- Strict C++ kernel-fast verifier for `FiniteCountTree` forests using pre-forced global constants. -/
def checkFiniteCountForestFast (spec : FiniteCountSpec) (roots : List FiniteCountTree) : Bool :=
  forceCountBool spec.valid fun sv =>
    sv &&
    Nat.beq roots.length (Nat.add spec.n 1) &&
    forceOptDICPS (sqrtCheckedF (DInterval.ofNat spec.n)) fun sqrtNOpt =>
      let rootBox := spec.rootBoxShift
      forceProbSlabCacheCPS (buildProbSlabCache spec.n rootBox.pL rootBox.pU) fun rootCache =>
        checkFiniteRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
          globalExpNegTbl rootCache sv spec rootBox 0 roots

/-- Assembles `checkFiniteCountForestFast spec roots = true` from pre-evaluated `sqrtNOpt` and
`rootCache` plus root-by-root verification `checkFiniteRootsAuxF ... = true`. -/
theorem checkFiniteCountForestFast_of_parts {spec : FiniteCountSpec} {roots : List FiniteCountTree}
    {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    (hsv : spec.valid = true)
    (hlen : Nat.beq roots.length (Nat.add spec.n 1) = true)
    (hsq : sqrtNOpt = sqrtCheckedF (DInterval.ofNat spec.n))
    (hrc : rootCache = buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU)
    (hroots : checkFiniteRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec spec.rootBoxShift 0 roots = true) :
    checkFiniteCountForestFast spec roots = true := by
  unfold checkFiniteCountForestFast
  simp only [forceCountBool_eq, hsv, hlen, Bool.true_and, forceOptDICPS_eq,
    forceProbSlabCacheCPS_eq, ← hsq, ← hrc, hroots]

/-- Exact boolean equivalence between `checkFiniteCountForestFast` and `checkFiniteCountForest`. -/
theorem checkFiniteCountForestFast_eq (spec : FiniteCountSpec) (roots : List FiniteCountTree) :
    checkFiniteCountForestFast spec roots = checkFiniteCountForest spec roots := by
  unfold checkFiniteCountForestFast checkFiniteCountForest
  simp only [forceCountBool_eq, forceOptDICPS_eq, sqrtCheckedF_eq, forceProbSlabCacheCPS_eq,
    globalPhi0F_eq, globalQuarticKF_eq, globalSigma10F_eq]
  cases hsv : spec.valid with
  | false => simp
  | true =>
    cases hlen : Nat.beq roots.length (Nat.add spec.n 1) with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      have h := checkFiniteRootsAuxF_eq globalExpNegTbl_valid
        (buildProbSlabCache_valid spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU)
        spec spec.rootBoxShift roots 0
      rwa [hsv] at h


/-! ## Configurable Slim Leaf & Chunked Slim Forest Evaluator -/

/-- Leaf certificate paired with per-leaf MGF exponent lists, horizon, and centered-MVT toggle. -/
structure SlimLeafCert where
  cert : FiniteLeafCert
  ownZs : List Nat
  incZs : List Nat
  mgfHorizon : Nat
  useCent : Bool

/-- Count-partition tree with `SlimLeafCert` leaves. -/
inductive SlimCountTree where
  | split (axis : Nat) (left right : SlimCountTree)
  | leaf (sc : SlimLeafCert)

def ownMgfUpperListNDIF (ownZs : List Nat) (n k : Nat)
    (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) : SInt :=
  let oneS := (DInterval.ofNat 1).lo
  if !SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo then oneS
  else ownMgfUpperNLoopDIF n k hiI qLo plLo o0 a1 alI ahI uhI ownZs oneS

def incomingLoopSelNDIF (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (selPProds : Nat → List PrepMgfProd) : Nat → Nat → Option (SInt × SInt × SInt)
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
    forceCountSInt (SInt.min direct.hi coupled.hi) fun vS =>
      forceCountDI (DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI) fun dl =>
        forceCountDI (DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI) fun dh =>
          if SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard then
            let vPt : DInterval := ⟨vS, vS⟩
            forceCountDI (DInterval.sq dl) fun dl2 =>
              forceCountDI (DInterval.sq dh) fun dh2 =>
                forceCountDI (DInterval.add vPt dl2) fun denR =>
                  forceCountDI (DInterval.add vPt dh2) fun denL =>
                    if denR.posGuard && denL.posGuard then
                      forceCountSInt (DInterval.divPos vPt denR).hi fun r0Cand =>
                        forceCountSInt (DInterval.divPos vPt denL).hi fun l0Val =>
                          let lipOpt : Option SInt :=
                            if Nat.beq vS.mag 0 then some SInt.zero
                            else if SInt.ble vS (DInterval.mulNat 3 dl2).lo then
                              let sqR := DInterval.sq denR
                              if sqR.posGuard then
                                forceOptSInt (some
                                  (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dl) sqR).hi)
                              else none
                            else if SInt.ble (DInterval.mulNat 3 dh2).hi vS then
                              let sqL := DInterval.sq denL
                              if sqL.posGuard then
                                forceOptSInt (some
                                  (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dh) sqL).hi)
                              else none
                            else
                              match sqrtCheckedF (DInterval.mulNat 3 vPt) with
                              | none => none
                              | some sr3V =>
                                if sr3V.posGuard then
                                  forceOptSInt (some (DInterval.divPos (DInterval.ofURat ⟨9, 8⟩) sr3V).hi)
                                else none
                          match lipOpt with
                          | none => none
                          | some lip0 =>
                            match evalIncMgfNCandsF expTbl n j k alI ahI r0Cand l0Val lip0 (selPProds j),
                                  incomingLoopSelNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selPProds
                                    rem (forceCountNat (Nat.add j 1) id) with
                            | some (bestR, bestL, bestLip), some (accR, accL, accLip) =>
                              let (_, bjHi) := getMassBoundsCached pCache n pl pu j
                              let mjPt : DInterval := ⟨bjHi, bjHi⟩
                              forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestR, bestR⟩).hi accR) fun outR =>
                                forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestL, bestL⟩).hi accL) fun outL =>
                                  forceCountSInt (SInt.add (DInterval.mul mjPt ⟨bestLip, bestLip⟩).hi accLip) fun outLip =>
                                    some (outR, outL, outLip)
                            | _, _ => none
                    else none
          else none

def incomingPerCountSlimNDIF (incZs : List Nat) (mgfHorizon : Nat)
    (phi0F : DInterval) (expTbl : List (Option DInterval))
    (pCache : ProbSlabCache) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    Option (SInt × SInt × SInt × SInt) :=
  let one := DInterval.ofNat 1
  forceCountDI (DInterval.sub one ⟨puI.hi, puI.hi⟩) fun qLo =>
    let plLo : DInterval := ⟨plI.lo, plI.lo⟩
    let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
    if nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo then
      match buildIncProductsNDIF n hiI qLo plLo o0 a1 ulI uhI incZs with
      | none => none
      | some prods =>
        prepMgfProdsCPS n alI ahI prods fun pprods =>
          let sel := fun j => if Nat.ble (Nat.sub j k) mgfHorizon then pprods else []
          match incomingLoopSelNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV sel
                  (Nat.sub n k) (Nat.add k 1) with
          | none => none
          | some (incR, incL, incLip) =>
            let t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
            let t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat n plI)
            forceCountSInt (SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                                     (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))) fun tHi =>
              forceCountDI (DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)) fun expDen =>
                if !expDen.posGuard then none
                else
                  forceCountDI (DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen) fun expArg =>
                    if SInt.blt expArg.hi (DInterval.ofNat 10).lo then
                      match sqrtCheckedF (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩),
                            expNegNonnegCheckedF expArg with
                      | some srDen, some eNeg =>
                        if srDen.posGuard then
                          forceCountSInt (DInterval.divPos (DInterval.mul phi0F eNeg) srDen).lo fun gaussLip =>
                            forceCountSInt (if SInt.ble incLip gaussLip then SInt.min incR incL else incR) fun incTot =>
                              some (incTot, incL, incLip, gaussLip)
                        else none
                      | _, _ => none
                    else
                      some (incR, incL, incLip, SInt.zero)
    else none

def checkSlimLeafStage4DIF (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) : Bool :=
  let n := spec.n
  let one := DInterval.ofNat 1
  forceCountDI (DInterval.mulNat n vlLo) fun nVl =>
    forceCountDI (DInterval.mulNat n vhHi) fun nVh =>
      let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
      if !nV.posGuard then false
      else
        forceCountDI (DInterval.mul lamI
          (DInterval.add one
            (DInterval.divPos
              (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat n pI))
                (DInterval.sub alphaI pI)) nV))) fun vRaw =>
          let vLo := SInt.maxZero vRaw.lo
          let vHi := vRaw.hi
          forceCountDI (DInterval.add (DInterval.mulNat (Nat.sub n k) s0)
            (DInterval.mulNat k s1)) fun vSum =>
            match mode with
            | .emptyVarId =>
              SInt.blt vHi vSum.lo || SInt.blt vSum.hi vLo
            | _ =>
              if !(SInt.ble vLo vSum.hi && SInt.ble vSum.lo vHi) then false
              else
                forceCountDI ⟨SInt.max vLo vSum.lo, SInt.min vHi vSum.hi⟩ fun vInt =>
                  forceCountSInt (getMassBoundsCached pCache n pL pU k).1 fun bkLo =>
                    forceCountSInt (getCumHiCached pCache n pL pU plI k) fun cumBkHi =>
                      forceCountDI (DInterval.sub one ⟨puI.hi, puI.hi⟩) fun qLo =>
                        let plLo : DInterval := ⟨plI.lo, plI.lo⟩
                        let a1Pt : DInterval := ⟨a1S, a1S⟩
                        let cheapRaw : SInt :=
                          if SInt.blt uhI.hi SInt.zero then
                            let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
                            let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
                            let chCant := if denCh.posGuard then (DInterval.divPos vMaxPt denCh).hi else one.lo
                            let chMgf := ownMgfUpperListNDIF ownZs n k hiI qLo plLo o0 a1Pt alI ahI uhI
                            SInt.min chCant chMgf
                          else one.lo
                        forceCountSInt cheapRaw fun cheapS =>
                          forceCountDI (DInterval.sub (DInterval.add (DInterval.ofNat k) ulI)
                            (DInterval.mulNat n puI)) fun numNorm =>
                            let denNormRaw : DInterval :=
                              if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
                              else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
                              else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
                            forceCountDI denNormRaw fun denNorm =>
                              match incomingPerCountSlimNDIF incZs mgfHorizon phi0F expTbl pCache n k pL pU plI puI pI loI hiI lamI alI ahI alphaI
                                      ulI uhI s0 s1 o0 a1Pt nVl nVh,
                                    normalLowerAnyDIF phi0F numNorm denNorm with
                              | some (incS, incLeftS, incLipS, gaussLipS), some normLoS =>
                                let centOpt : Option SInt :=
                                  if useCent then
                                    centeredBinomGaussNDIF phi0F pCache n k pL pU plI puI pI loI hiI ulI nVl nVh
                                  else
                                    forceOptSInt (some (SInt.sub cumBkHi normLoS))
                                match centOpt with
                                | none => false
                                | some centHiS =>
                                  checkFiniteLeafStage4ModeDIF sqrtNOpt quarticKF sigma10F spec k mode
                                    plI puI vlLo vhHi sI ulI uhI s0 s1 vInt o0 o1
                                    a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS
                                    bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS
                              | _, _ => false

def checkSlimLeafStage3DIF (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) : Bool :=
  let one := DInterval.ofNat 1
  forceCountSInt (SInt.min (DInterval.ofURat spec.outer0).hi
    (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rNeg) ⟨srHi, srHi⟩) ⟨plI.lo, plI.lo⟩).hi)
    fun o0S =>
    forceCountSInt (SInt.min (DInterval.ofURat spec.outer1).hi
      (DInterval.sub (DInterval.mul (DInterval.ofURat spec.rPos) ⟨srHi, srHi⟩)
        (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi) fun o1S =>
      let o0 : DInterval := ⟨o0S, o0S⟩
      let o1 : DInterval := ⟨o1S, o1S⟩
      forceCountDI (DInterval.sub one pI) fun oneSubP =>
        forceCountDI (DInterval.ofURat spec.rhoLo) fun rlI =>
          forceCountDI (DInterval.ofURat spec.rhoHi) fun rhI =>
            forceCountDI (DInterval.ofURat spec.lamMax) fun lamMaxI =>
              forceCountDI (DInterval.ofURat spec.d0) fun d0I =>
                forceCountDI (DInterval.ofURat spec.gCharge) fun gChI =>
                  if !(o0.posGuard && o1.posGuard && pI.posGuard && oneSubP.posGuard &&
                       lamMaxI.posGuard && gChI.posGuard) then false
                  else
                    let loPt : DInterval := ⟨loI.lo, loI.lo⟩
                    forceCountSInt (DInterval.sub
                      (DInterval.sub ⟨dCapS, dCapS⟩ (DInterval.ofURat spec.bCharge))
                      (DInterval.mul (DInterval.ofURat spec.hCharge) loPt)).hi fun budgetHi =>
                      match cert.mode with
                      | .emptyPhaseResource => SInt.blt budgetHi SInt.zero
                      | _ =>
                        if !SInt.ble SInt.zero budgetHi then false
                        else
                          let dAffS := (DInterval.mul d0I
                            (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
                          let dBudS := (DInterval.divPos ⟨budgetHi, budgetHi⟩ gChI).hi
                          forceCountSInt (SInt.min dAffS dBudS) fun dS =>
                            if SInt.blt dS SInt.zero then
                              match cert.mode with
                              | .emptySupportVar => true
                              | _ => false
                            else
                              forceCountDI (DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI))
                                oneSubP) fun s0Init =>
                                forceCountDI (DInterval.divPos (DInterval.mul sI alphaI) pI) fun s1Init =>
                                  forceCountSInt (DInterval.sub ⟨puI.hi, puI.hi⟩
                                    (DInterval.mul (DInterval.ofURat spec.gapA) ⟨srLo, srLo⟩)).hi fun sign0S =>
                                    forceCountSInt (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
                                      (DInterval.mul (DInterval.ofURat spec.gapB) ⟨srLo, srLo⟩)).hi fun sign1S =>
                                      forceCountSInt (SInt.max (DInterval.ofURat b.a0L).lo
                                        (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo) fun a0lS =>
                                        forceCountSInt (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo fun l1S =>
                                          forceCountSInt (SInt.min (SInt.min (DInterval.ofURat b.a0U).hi
                                            (SInt.sub dS l1S)) sign0S) fun a0hS =>
                                            forceCountSInt (SInt.min (SInt.sub dS a0lS) sign1S) fun a1InitS =>
                                              if !(SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) then
                                                match cert.mode with
                                                | .emptySupportVar => true
                                                | _ => false
                                              else
                                                forceCountSInt (SInt.min s0Init.hi
                                                  (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi) fun s0Hi1 =>
                                                  forceCountSInt (SInt.min s1Init.hi
                                                    (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi) fun s1Hi1 =>
                                                    if !(SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) then
                                                      match cert.mode with
                                                      | .emptySupportVar => true
                                                      | _ => false
                                                    else if !(SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) then false
                                                    else
                                                      let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
                                                      let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
                                                      let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                                                      let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                                                      forceCountSInt (sharpBinLoRaw ⟨sigma10F.lo, sigma10F.lo⟩ ⟨plI.lo, plI.lo⟩ ⟨puI.hi, puI.hi⟩) fun sharpBinLo =>
                                                        forceOptDICPS (sqrtCheckedF (fastPowDI (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3)) fun h3HiOpt =>
                                                          match cert.mode with
                                                          | .emptySharpGap =>
                                                            if sharpGatesPosDIF sigma10F plI puI vlI s0Mid s1Mid o0S o1S dS then
                                                              match sharpLowerPrepDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid a0lS SInt.zero o0S o1S with
                                                              | some vSl => SInt.blt dCapS vSl
                                                              | none => false
                                                            else false
                                                          | _ =>
                                                            match applyMonoSharpCutsDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                    a0lS l1S o0S o1S dS dCapS a0hS a1InitS cert.monoCuts with
                                                            | none => false
                                                            | some (a0MonoS, a1MonoS) =>
                                                              forceCountSInt a0MonoS fun a0MonoF =>
                                                                forceCountSInt a1MonoS fun a1MonoF =>
                                                                  match applySharpCutsDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                          a0lS l1S dS dCapS a0MonoF a1MonoF cert.sharpCuts with
                                                                  | none => false
                                                                  | some (a0S, a1S) =>
                                                                    forceCountSInt a0S fun a0SF =>
                                                                      forceCountSInt a1S fun a1SF =>
                                                                        match cert.mode with
                                                                        | .emptySharpBox =>
                                                                          match boxSharpLowerPrepDIF sigma10F sharpBinLo h3HiOpt plI puI vlI s0Mid s1Mid
                                                                                  a0lS a0SF l1S a1SF dS with
                                                                          | some vBsl => SInt.blt dCapS vBsl
                                                                          | none => false
                                                                        | _ =>
                                                                          let a0Pt : DInterval := ⟨a0SF, a0SF⟩
                                                                          let a1Pt : DInterval := ⟨a1SF, a1SF⟩
                                                                          forceCountSInt (SInt.min s0Mid.hi (DInterval.mul o0 a0Pt).hi) fun s0Hi2 =>
                                                                            forceCountSInt (SInt.min s1Mid.hi (DInterval.mul o1 a1Pt).hi) fun s1Hi2 =>
                                                                              if !(SInt.ble s0Mid.lo s0Hi2 && SInt.ble s1Mid.lo s1Hi2) then
                                                                                match cert.mode with
                                                                                | .emptySupportVar => true
                                                                                | _ => false
                                                                              else
                                                                                let s0 : DInterval := ⟨s0Mid.lo, s0Hi2⟩
                                                                                let s1 : DInterval := ⟨s1Mid.lo, s1Hi2⟩
                                                                                match boundedCubicLoDIF s0 a0SF,
                                                                                      boundedCubicLoDIF s1 a1SF,
                                                                                      cubicUpperHiDIF s0 o0S,
                                                                                      cubicUpperHiDIF s1 o1S,
                                                                                      h3HiOpt,
                                                                                      sqrtCheckedF
                                                                                        (fastPowDI (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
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
                                                                                    forceCountSInt (SInt.max rlI.lo
                                                                                      (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ h3HiPt).lo) fun rhoLoS =>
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
                                                                                      forceCountSInt (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ h3LoPt).hi fun rhoLawHiS =>
                                                                                        match cert.mode with
                                                                                        | .emptyRhoUpper =>
                                                                                          SInt.blt rawHi.hi SInt.zero || SInt.blt rhoLawHiS rlI.lo
                                                                                        | .emptyRhoBranch =>
                                                                                          SInt.blt (SInt.min rhI.hi rhoLawHiS) rhoLoS
                                                                                        | _ =>
                                                                                          checkSlimLeafStage4DIF ownZs incZs mgfHorizon useCent
                                                                                            phi0F sqrtNOpt quarticKF sigma10F
                                                                                            expTbl pCache spec k b.pL b.pU cert.mode
                                                                                            plI puI pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI
                                                                                            sI s0 s1 o0 o1 a0lS a0SF a1SF o0S o1S dS dCapS h3Hi h3Lo
                                                                                            rhoLoS c0uS c1uS
                                                                                | _, _, _, _, _, _ => false

def checkSlimLeafDIF (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(specValid && Nat.ble k spec.n && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    forceCountDI (DInterval.ofURat b.pL) fun plI =>
      forceCountDI (DInterval.ofURat b.pU) fun puI =>
        forceCountDI (DInterval.hullURat b.pL b.pU) fun pI =>
          forceCountDI (DInterval.mul plI (DInterval.sub one plI)) fun vLeft =>
            forceCountDI (DInterval.mul puI (DInterval.sub one puI)) fun vRight =>
              forceCountDI ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩ fun vlI =>
                let vhRaw : DInterval :=
                  if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
                  else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
                        SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
                forceCountDI vhRaw fun vhI =>
                  forceCountDI (DInterval.ofURat b.lamL) fun loI0 =>
                    forceCountDI (DInterval.ofURat b.lamU) fun hiI0 =>
                      forceCountDI (DInterval.ofURat b.alL) fun alI0 =>
                        forceCountDI (DInterval.ofURat b.alU) fun ahI0 =>
                          forceCountDI (DInterval.hullURat b.alL b.alU) fun alphaI0 =>
                            match stage1ContractDIF spec plI puI pI vlI vhI alI0 ahI0 alphaI0 loI0.lo hiI0.hi with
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
                              forceCountSInt loS fun loSF =>
                                forceCountSInt hiS fun hiSF =>
                                  forceCountDI alI fun alIF =>
                                    forceCountDI ahI fun ahIF =>
                                      forceCountDI alphaI fun alphaIF =>
                                        if !SInt.ble SInt.zero loSF || !SInt.ble loSF hiSF then false
                                        else
                                          forceCountDI ⟨loSF, SInt.max loSF (SInt.min hiSF loI0.hi)⟩ fun loI =>
                                            forceCountDI ⟨SInt.min hiSF (SInt.max loSF hiI0.lo), hiSF⟩ fun hiI =>
                                              let lamI : DInterval := ⟨loSF, hiSF⟩
                                              forceCountDI (DInterval.divNat lamI spec.n) fun sI =>
                                                forceCountDI (DInterval.ofSRat uL) fun ulI =>
                                                  forceCountDI (DInterval.ofSRat uU) fun uhI =>
                                                    match sqrtCheckedF (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩),
                                                          sqrtCheckedF (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
                                                    | some srLoD, some srHiD =>
                                                      let srLo := srLoD.lo
                                                      let srHi := srHiD.hi
                                                      if !SInt.ble ulI.lo uhI.hi then false
                                                      else
                                                        let sr : DInterval := ⟨srLo, srHi⟩
                                                        if !sr.posGuard then false
                                                        else
                                                          forceCountDI (DInterval.divPos
                                                            (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                                                              (DInterval.mulNat spec.n pI)) sr) fun hRaw =>
                                                            let hmHi := (DInterval.ofURat spec.hMinus).hi
                                                            let hpHi := (DInterval.ofURat spec.hPlus).hi
                                                            forceCountSInt (SInt.max hRaw.lo (SInt.negate hmHi)) fun hlS =>
                                                              forceCountSInt (SInt.min hRaw.hi hpHi) fun hhS =>
                                                                match cert.mode with
                                                                | .emptyPhase => SInt.blt hhS hlS
                                                                | _ =>
                                                                  if !SInt.ble hlS hhS then false
                                                                  else
                                                                    match forceOptSInt (quadraticCapFiniteDI spec.n spec.dCap spec.quads ⟨hlS, hhS⟩) with
                                                                    | none => false
                                                                    | some dCapS =>
                                                                      match cert.mode with
                                                                      | .emptyNegBudget => SInt.blt dCapS SInt.zero
                                                                      | _ =>
                                                                        if !SInt.ble SInt.zero dCapS then false
                                                                        else
                                                                          checkSlimLeafStage3DIF ownZs incZs mgfHorizon useCent
                                                                            phi0F sqrtNOpt quarticKF sigma10F
                                                                            expTbl pCache spec k b cert
                                                                            plI puI pI vlI vhI loI hiI lamI alIF ahIF alphaIF ulI uhI sI
                                                                            srLo srHi dCapS
                                                    | _, _ => false

def checkSlimTreeAuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) :
    SlimCountTree → Bool
  | .leaf sc =>
    forceCountBool
      (checkSlimLeafDIF sc.ownZs sc.incZs sc.mgfHorizon sc.useCent
        phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k curBox sc.cert) id
  | .split axis left right =>
    match splitBox5ShiftMidF curBox axis with
    | none => false
    | some (lBox, rBox) =>
      if Nat.beq axis 0 then
        forceProbSlabCacheCPS (buildProbSlabCache spec.n lBox.pL lBox.pU) fun lCache =>
          forceCountBool (checkSlimTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl lCache specValid spec k lBox left) fun okL =>
            if okL then
              forceProbSlabCacheCPS (buildProbSlabCache spec.n rBox.pL rBox.pU) fun rCache =>
                checkSlimTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rCache specValid spec k rBox right
            else false
      else
        forceCountBool (checkSlimTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k lBox left) fun okL =>
          if okL then
            checkSlimTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k rBox right
          else false

def checkSlimRootsAuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval) (quarticKF sigma10F : DInterval)
    (expTbl : List (Option DInterval)) (rootCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    Nat → List SlimCountTree → Bool
  | k, [] => Nat.beq k (Nat.add spec.n 1)
  | k, t :: ts =>
    if Nat.ble k spec.n then
      forceCountBool (checkSlimTreeAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache specValid spec k rootBox t) fun ok =>
        if ok then
          forceCountNat (Nat.add k 1) fun k1 =>
            checkSlimRootsAuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache specValid spec rootBox k1 ts
        else false
    else false

/-- Evaluates a single `SlimCountTree` subtree `(k, curBox, t)` using pre-forced global constants. -/
def checkSlimSubtreeFast (sqrtNOpt : Option DInterval) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) (t : SlimCountTree) : Bool :=
  checkSlimTreeAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
    globalExpNegTbl pCache true spec k curBox t

/-- Subtree composition along any non-probability axis (`axis ≠ 0`) for `SlimCountTree`. -/
theorem checkSlimSubtreeFast_split_non0 {sqrtNOpt : Option DInterval} {pCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {axis : Nat} {left right : SlimCountTree}
    (hax : Nat.beq axis 0 = false)
    (hsp : splitBox5ShiftMidF curBox axis = some (lBox, rBox))
    (hL : checkSlimSubtreeFast sqrtNOpt pCache spec k lBox left = true)
    (hR : checkSlimSubtreeFast sqrtNOpt pCache spec k rBox right = true) :
    checkSlimSubtreeFast sqrtNOpt pCache spec k curBox (.split axis left right) = true := by
  unfold checkSlimSubtreeFast at *
  unfold checkSlimTreeAuxF
  rw [hsp, hax]
  simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq, hL, hR]

/-- Subtree composition along the probability axis (`axis = 0`) for `SlimCountTree`. -/
theorem checkSlimSubtreeFast_split_ax0 {sqrtNOpt : Option DInterval}
    {pCache lCache rCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {left right : SlimCountTree}
    (hsp : splitBox5ShiftMidF curBox 0 = some (lBox, rBox))
    (hlc : lCache = buildProbSlabCache spec.n lBox.pL lBox.pU)
    (hrc : rCache = buildProbSlabCache spec.n rBox.pL rBox.pU)
    (hL : checkSlimSubtreeFast sqrtNOpt lCache spec k lBox left = true)
    (hR : checkSlimSubtreeFast sqrtNOpt rCache spec k rBox right = true) :
    checkSlimSubtreeFast sqrtNOpt pCache spec k curBox (.split 0 left right) = true := by
  unfold checkSlimSubtreeFast at *
  unfold checkSlimTreeAuxF
  rw [hsp]
  change (if true then _ else _) = true
  simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq, ← hlc, ← hrc, hL, hR]

/-- Root-list step lemma for assembling `checkSlimRootsAuxF` from individual root theorems. -/
theorem checkSlimRootsFast_cons {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    {spec : FiniteCountSpec} {rootBox : Box5Shift} {k k1 : Nat}
    {t : SlimCountTree} {ts : List SlimCountTree}
    (hle : Nat.ble k spec.n = true)
    (hk1 : Nat.add k 1 = k1)
    (ht : checkSlimSubtreeFast sqrtNOpt rootCache spec k rootBox t = true)
    (hts : checkSlimRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k1 ts = true) :
    checkSlimRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k (t :: ts) = true := by
  unfold checkSlimRootsAuxF
  unfold checkSlimSubtreeFast at ht
  simp only [hle, ↓reduceIte, forceCountBool_eq, ht, forceCountNat_eq, hk1, hts]

/-- Strict C++ kernel-fast verifier for `SlimCountTree` forests. -/
def checkSlimCountForestFast (spec : FiniteCountSpec) (roots : List SlimCountTree) : Bool :=
  forceCountBool spec.valid fun sv =>
    sv &&
    Nat.beq roots.length (Nat.add spec.n 1) &&
    forceOptDICPS (sqrtCheckedF (DInterval.ofNat spec.n)) fun sqrtNOpt =>
      let rootBox := spec.rootBoxShift
      forceProbSlabCacheCPS (buildProbSlabCache spec.n rootBox.pL rootBox.pU) fun rootCache =>
        checkSlimRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
          globalExpNegTbl rootCache sv spec rootBox 0 roots

/-- Assembles `checkSlimCountForestFast spec roots = true` from pre-evaluated `sqrtNOpt` and `rootCache`. -/
theorem checkSlimCountForestFast_of_parts {spec : FiniteCountSpec} {roots : List SlimCountTree}
    {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    (hsv : spec.valid = true)
    (hlen : Nat.beq roots.length (Nat.add spec.n 1) = true)
    (hsq : sqrtNOpt = sqrtCheckedF (DInterval.ofNat spec.n))
    (hrc : rootCache = buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU)
    (hroots : checkSlimRootsAuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec spec.rootBoxShift 0 roots = true) :
    checkSlimCountForestFast spec roots = true := by
  unfold checkSlimCountForestFast
  simp only [forceCountBool_eq, hsv, hlen, Bool.true_and, forceOptDICPS_eq,
    forceProbSlabCacheCPS_eq, ← hsq, ← hrc, hroots]

end BerryEsseen.FiniteCountFast
