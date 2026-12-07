module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Probability.DirectGaussianSupport

/-!
# Executable `DInterval` Checker for the Direct Gaussian Support Criterion

Provides a pure `Bool`/`Nat`/`URat`/`SInt`/`DInterval` executable verifier
(`evalDirectSupportBounds`, `checkDirectSupportRow`) and proves complete real
soundness (`checkDirectSupportRow_sound`) for Lemma `j:finite:direct-gaussian-support-criterion`
and Proposition `j:finite:supportrows` (`main.tex`, lines 2759–2824).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Pure `DInterval` Gaussian PDF / CDF Enclosures and Grid Reducer -/

/-- Tight `2^60` interval enclosure of `φ(0) = 1 / √(2π)` from `phi0RatLo` and `phi0RatHi`. -/
def phi0DI : DInterval :=
  ⟨(DInterval.ofURat ⟨398942280401, 1000000000000⟩).lo,
   (DInterval.ofURat ⟨398942280402, 1000000000000⟩).hi⟩

/-- Outward `2^60` enclosure of `Real.exp (-u)` on `u ∈ [0, 64]` via `u = 64 * (u / 64)` and
six range-reduction squarings. -/
def expNeg64Checked (uI : DInterval) : Option DInterval :=
  match DInterval.expNegUnitChecked (DInterval.divNat uI 64) with
  | none => none
  | some e0 =>
    let e1 := DInterval.sq e0
    let e2 := DInterval.sq e1
    let e3 := DInterval.sq e2
    let e4 := DInterval.sq e3
    let e5 := DInterval.sq e4
    (DInterval.sq e5).letForce fun out => some out

/-- Outward `2^60` enclosure of `gaussianPDFReal 0 1 u = φ(0) * exp(-u^2 / 2)` on `|u| ≤ 11`. -/
def gaussPDFChecked (uI : DInterval) : Option DInterval :=
  match expNeg64Checked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => none
  | some e => (DInterval.mul phi0DI e).letForce fun out => some out

/-- Range-adaptive pair count `m` for `gaussHalfIntPoly (2 * m)` / `(2 * m + 1)` on `[0, 7/2]`. -/
def gaussHalfIntOrder (uHi : SInt) : Nat :=
  if SInt.ble uHi (DInterval.ofNat 1).hi then 3
  else if SInt.ble uHi (DInterval.ofNat 2).hi then 5
  else if SInt.ble uHi (DInterval.ofNat 3).hi then 8
  else 10

/-- Single-pass running-power loop accumulating `∑_{j = k}^{k + rem - 1} (-1)^j u^(2j+1) / (2^j j! (2j+1))`
together with the terminal `(uPow, d2kFact)` state at `k + rem`. -/
def gaussHalfIntLoop (u2 : DInterval) (rem k : Nat)
    (uPow : DInterval) (d2kFact : Nat) (acc : DInterval) : DInterval × DInterval × Nat :=
  match rem with
  | 0 => (acc, uPow, d2kFact)
  | rem' + 1 =>
    let denom := Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1)
    let t := DInterval.divNat uPow denom
    let term := if Nat.beq (Nat.mod k 2) 0 then t else DInterval.neg t
    let acc' := DInterval.add acc term
    let uPow' := DInterval.mul uPow u2
    let d2kFact' := Nat.mul d2kFact (Nat.mul 2 (Nat.add k 1))
    gaussHalfIntLoop u2 rem' (Nat.add k 1) uPow' d2kFact' acc'

/-- Outward `2^60` enclosure of `gaussianCDF u` for `u ≥ 0`:
uses single-pass range-adaptive alternating Gaussian integral polynomials on `[0, 7/2]`
and Mills' tail ratio `1 - φ(u) / u ≤ Φ(u) ≤ 1` for larger `u > 0`. -/
def gaussCDFNonnegChecked (uI : DInterval) : Option DInterval :=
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
      match gaussPDFChecked uLoPt with
      | none => none
      | some pdfLo =>
        let tail := DInterval.divPos pdfLo uLoPt
        some ⟨(DInterval.sub oneDI tail).lo, oneDI.hi⟩
    else none
  else none

/-- Outward `2^60` enclosure of `gaussianCDF ((num40.toInt : ℝ) / 40 / m)` given `sqrtM`
enclosing `m > 0`. -/
def gaussCDFRat40DivSqrtChecked (num40 : SInt) (sqrtM : DInterval) : Option DInterval :=
  if Nat.beq num40.mag 0 then
    some (DInterval.ofURat ⟨1, 2⟩)
  else
    let uI := DInterval.divPos (DInterval.ofURat ⟨num40.mag, 40⟩) sqrtM
    match gaussCDFNonnegChecked uI with
    | none => none
    | some c =>
      if num40.neg then
        (DInterval.sub (DInterval.ofNat 1) c).letForce fun out => some out
      else
        c.letForce fun out => some out

/-- Evaluates `(Gn.hi, -Gn.lo)` at grid node `H_k = -H0 + (step40 / 40) * k = (step40 * k - 40 * H0) / 40`. -/
def evalDirectGridNode (step40 n R40 H0 k : Nat)
    (sqrtN sqrtNm1 nSqrtN RI R2m1 : DInterval) : Option (SInt × SInt) :=
  let H40 := SInt.sub (SInt.ofNatUnscaled (Nat.mul step40 k)) (SInt.ofNatUnscaled (Nat.mul 40 H0))
  let HmR40 := SInt.sub H40 (SInt.ofNatUnscaled R40)
  match gaussCDFRat40DivSqrtChecked HmR40 sqrtNm1,
        gaussCDFRat40DivSqrtChecked H40 sqrtN with
  | some cdfW, some cdfZ =>
    let pdfOpt : Option DInterval :=
      if Nat.beq H40.mag 0 then some phi0DI
      else gaussPDFChecked (DInterval.divPos (DInterval.ofURat ⟨H40.mag, 40⟩) sqrtN)
    match pdfOpt with
    | none => none
    | some pdfZ =>
      let absHI := DInterval.ofURat ⟨H40.mag, 40⟩
      let HI := if H40.neg then DInterval.neg absHI else absHI
      let term1 := DInterval.mul nSqrtN (DInterval.sub cdfW cdfZ)
      let term2 := DInterval.mul (DInterval.mulNat n RI) pdfZ
      let term3 := DInterval.mul (DInterval.mul (DInterval.divNat HI 2) R2m1) pdfZ
      let Gn := DInterval.add (DInterval.add term1 term2) term3
      Gn.hi.letForce fun hiVal =>
        (SInt.negate Gn.lo).letForce fun negVal =>
          some (hiVal, negVal)
  | _, _ => none

/-- Balanced binary-tree maximum over grid indices `start, ..., start + count - 1`
(max recursion depth `≤ 12`, keeping C++ kernel WHNF shallow). -/
def evalDirectGridMaxTree (fuel start count step40 n R40 H0 : Nat)
    (sqrtN sqrtNm1 nSqrtN RI R2m1 : DInterval) : Option (SInt × SInt) :=
  if Nat.beq count 0 then
    none
  else if Nat.beq count 1 then
    evalDirectGridNode step40 n R40 H0 start sqrtN sqrtNm1 nSqrtN RI R2m1
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let half := Nat.div count 2
      match evalDirectGridMaxTree fuel' start half step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1,
            evalDirectGridMaxTree fuel' (Nat.add start half) (Nat.sub count half)
              step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 with
      | some (pL, nL), some (pR, nR) =>
        (SInt.max pL pR).letForce fun pM =>
          (SInt.max nL nR).letForce fun nM =>
            some (pM, nM)
      | _, _ => none

/-- Exact `Nat` check of `2 ≤ n`, `1 ≤ R = R40 / 40`, `5 √n ≤ H0`, and `R + 5 √(n - 1) ≤ H0`. -/
def checkDirectTailThresholdsNat (n R40 H0 : Nat) : Bool :=
  Nat.ble 2 n &&
    Nat.ble 40 R40 &&
    Nat.ble 1 H0 &&
    Nat.ble (Nat.mul 25 n) (Nat.mul H0 H0) &&
    Nat.ble R40 (Nat.mul 40 H0) &&
    (let diff := Nat.sub (Nat.mul 40 H0) R40
     Nat.ble (Nat.mul 40000 (Nat.sub n 1)) (Nat.mul diff diff))

/-- Computes global upper bounds `(Upos, Uneg)` on `± predecessorGaussianTerm n H (R40 / 40)`
over all `H : ℝ` via `1 / m`-mesh grid evaluation (`1 ≤ m`, `m ∣ 40`), `M_{n, R} / (8 * m^2)`
chord interpolation, and `5σ` exterior tail bounds. -/
def evalDirectSupportBoundsMesh (m n R40 H0 : Nat) : Option (SInt × SInt) :=
  if Nat.ble 1 m && Nat.beq (Nat.mod 40 m) 0 && checkDirectTailThresholdsNat n R40 H0 then
    match DInterval.sqrtCheckedPos (DInterval.ofNat n),
          DInterval.sqrtCheckedPos (DInterval.ofNat (Nat.sub n 1)) with
    | some sqrtN, some sqrtNm1 =>
      let step40 := Nat.div 40 m
      let chordDiv := Nat.mul 8 (Nat.mul m m)
      let nSqrtN := DInterval.mulNat n sqrtN
      let RI := DInterval.ofURat ⟨R40, 40⟩
      let R2m1 := DInterval.sub (DInterval.sq RI) (DInterval.ofNat 1)
      let MnR :=
        DInterval.add
          (DInterval.add
            (DInterval.mul (DInterval.divNat sqrtN 4)
              (DInterval.ofURat ⟨Nat.sub (Nat.mul 2 n) 1, Nat.sub n 1⟩))
            (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) RI))
          (DInterval.divPos (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) R2m1) sqrtN)
      let chordHi := (DInterval.divNat MnR chordDiv).hi
      let zH0 := DInterval.divPos (DInterval.ofNat H0) sqrtN
      match gaussPDFChecked zH0 with
      | none => none
      | some pdfH0 =>
        let tauI := DInterval.ofURat ⟨3, 10000000⟩
        let tailI :=
          DInterval.add
            (DInterval.mul nSqrtN tauI)
            (DInterval.mul
              (DInterval.add (DInterval.mulNat n RI)
                (DInterval.mul (DInterval.ofURat ⟨H0, 2⟩) R2m1))
              pdfH0)
        let nodeCount := Nat.add (Nat.mul (Nat.mul 2 m) H0) 1
        match evalDirectGridMaxTree 12 0 nodeCount step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 with
        | none => none
        | some (maxPos, maxNeg) =>
          let Upos := SInt.max (SInt.add maxPos chordHi) tailI.hi
          let Uneg := SInt.max (SInt.add maxNeg chordHi) tailI.hi
          Upos.letForce fun up => Uneg.letForce fun un => some (up, un)
    | _, _ => none
  else none

/-- Default `1 / 10`-mesh global upper bounds (`m = 10`). -/
def evalDirectSupportBounds (n R40 H0 : Nat) : Option (SInt × SInt) :=
  evalDirectSupportBoundsMesh 10 n R40 H0

/-- Exact `Nat` check of `r^2 * (1 - b^2) < (1 + b^2)^2` and `0 ≤ b < 1`. -/
def checkDirectBetaCapNat (r b : URat) : Bool :=
  r.valid && b.valid && URat.ltVal b ⟨1, 1⟩ &&
    (let bd2 := Nat.mul b.den b.den
     let bn2 := Nat.mul b.num b.num
     let lhs := Nat.mul (Nat.mul (Nat.mul r.num r.num) bd2) (Nat.sub bd2 bn2)
     let sum2 := Nat.add bd2 bn2
     let rhs := Nat.mul (Nat.mul r.den r.den) (Nat.mul sum2 sum2)
     Nat.ble (Nat.add lhs 1) rhs)

/-- Exact `Nat` check of `supportScaleExcess (n : ℝ) ≤ 91 / 1000` (`10^6 n^3 ≤ (n - 1)(1000n + 591)^2`). -/
def checkDirectScaleExcess91Nat (n : Nat) : Bool :=
  Nat.ble 2 n &&
    (let lhs := Nat.mul 1000000 (Nat.mul n (Nat.mul n n))
     let s := Nat.add (Nat.mul 1000 n) 591
     let rhs := Nat.mul (Nat.sub n 1) (Nat.mul s s)
     Nat.ble lhs rhs)

/-- Checks the polynomial ray gates and margin inequalities given `(Upos, Uneg)` at `c = 819 / 2000`,
`e = 91 / 1000`. -/
def checkDirectSupportRowWithBounds (n : Nat) (r b : URat) (R40 : Nat)
    (Upos Uneg : SInt) : Bool :=
  checkDirectScaleExcess91Nat n &&
    checkDirectBetaCapNat r b &&
    Nat.ble 40 R40 &&
    (let rI := DInterval.ofURat r
     let bI := DInterval.ofURat b
     let RI := DInterval.ofURat ⟨R40, 40⟩
     let cI := DInterval.ofURat ⟨819, 2000⟩
     let eI := DInterval.ofURat ⟨91, 1000⟩
     let R2 := DInterval.sq RI
     let R3 := DInterval.pow RI 3
     let QR :=
       DInterval.add
         (DInterval.add
           (DInterval.add (DInterval.neg R3)
             (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) rI) R2))
           (DInterval.mulNat 3 (DInterval.mul bI RI)))
         (DInterval.mul rI eI)
     let Q1R :=
       DInterval.add
         (DInterval.add (DInterval.neg (DInterval.mulNat 3 R2))
           (DInterval.mulNat 3 (DInterval.mul rI RI)))
         (DInterval.mulNat 3 bI)
     let Q2R :=
       DInterval.add (DInterval.neg (DInterval.mulNat 6 RI)) (DInterval.mulNat 3 rI)
     let LR :=
       DInterval.add
         (DInterval.mul (DInterval.ofURat ⟨2, 5⟩)
           (DInterval.add (DInterval.add (DInterval.divNat R2 2) (DInterval.ofURat ⟨1, 2⟩)) eI))
         (DInterval.mul cI Q1R)
     let L1R :=
       DInterval.add
         (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) RI)
         (DInterval.mul cI Q2R)
     let cQR := DInterval.mul cI QR
     SInt.blt QR.hi SInt.zero &&
       SInt.blt Q1R.hi SInt.zero &&
       SInt.blt Q2R.hi SInt.zero &&
       SInt.blt LR.hi SInt.zero &&
       SInt.blt L1R.hi SInt.zero &&
       SInt.blt (SInt.add Upos cQR.hi) SInt.zero &&
       SInt.blt (SInt.add Uneg cQR.hi) SInt.zero)

/-- Mesh-parameterized single-row verifier for `(m, n, r, b, R40, H0)` (`1 ≤ m`, `m ∣ 40`). -/
def checkDirectSupportRowMesh (m n : Nat) (r b : URat) (R40 H0 : Nat) : Bool :=
  match evalDirectSupportBoundsMesh m n R40 H0 with
  | none => false
  | some (Upos, Uneg) => checkDirectSupportRowWithBounds n r b R40 Upos Uneg

/-- Complete single-row verifier for `(n, r, b, R40, H0)` at default `1 / 10` mesh (`m = 10`). -/
def checkDirectSupportRow (n : Nat) (r b : URat) (R40 H0 : Nat) : Bool :=
  checkDirectSupportRowMesh 10 n r b R40 H0

/-! ## 2. Real Soundness of the `DInterval` Enclosures and Grid Reducer -/

private theorem nat_beq_true' {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

private theorem option_ite_some' {α : Type*} {cond : Bool} {v out : α}
    (h : (if cond then some v else none) = some out) :
    cond = true ∧ v = out := by
  cases cond
  · simp at h
  · simpa using h

private theorem option_ite_bind_some' {α : Type*} {cond : Bool} {opt : Option α} {out : α}
    (h : (if cond then opt else none) = some out) :
    cond = true ∧ opt = some out := by
  cases cond
  · simp at h
  · simpa using h

theorem mem_phi0DI : phi0DI.mem (gaussianPDFReal 0 1 0) := by
  have hlo_mem := DInterval.mem_ofURat (q := ⟨398942280401, 1000000000000⟩) (by decide)
  have hhi_mem := DInterval.mem_ofURat (q := ⟨398942280402, 1000000000000⟩) (by decide)
  have hlo_eq : (⟨398942280401, 1000000000000⟩ : URat).toReal = (phi0RatLo : ℝ) := by
    unfold URat.toReal phi0RatLo; norm_num
  have hhi_eq : (⟨398942280402, 1000000000000⟩ : URat).toReal = (phi0RatHi : ℝ) := by
    unfold URat.toReal phi0RatHi; norm_num
  refine ⟨?_, ?_⟩
  · exact hlo_mem.1.trans (hlo_eq.trans_lt phi0RatLo_lt).le
  · exact (lt_phi0RatHi.trans_eq hhi_eq.symm).le.trans hhi_mem.2

theorem mem_expNeg64Checked {uI out : DInterval} {u : ℝ}
    (h : expNeg64Checked uI = some out) (hu : uI.mem u) :
    out.mem (Real.exp (-u)) := by
  unfold expNeg64Checked at h
  cases he0 : DInterval.expNegUnitChecked (DInterval.divNat uI 64) with
  | none => rw [he0] at h; cases h
  | some e0 =>
    rw [he0] at h
    simp only [DInterval.letForce_eq, Option.some.injEq] at h
    subst h
    have hm0 := DInterval.mem_expNegUnitChecked he0 (DInterval.mem_divNat hu (by decide : 1 ≤ 64))
    have hm1 := DInterval.mem_sq hm0
    have hm2 := DInterval.mem_sq hm1
    have hm3 := DInterval.mem_sq hm2
    have hm4 := DInterval.mem_sq hm3
    have hm5 := DInterval.mem_sq hm4
    have hm6 := DInterval.mem_sq hm5
    have hexp_eq :
        (((((Real.exp (-(u / ((64 : Nat) : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (-u) := by
      simp only [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [hexp_eq] at hm6

theorem mem_gaussPDFChecked {uI out : DInterval} {u : ℝ}
    (h : gaussPDFChecked uI = some out) (hu : uI.mem u) :
    out.mem (gaussianPDFReal 0 1 u) := by
  unfold gaussPDFChecked at h
  cases he : expNeg64Checked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [DInterval.letForce_eq, Option.some.injEq] at h
    subst h
    have hsq := DInterval.mem_divNat (DInterval.mem_sq hu) (by decide : 1 ≤ 2)
    have hmem_e := mem_expNeg64Checked he hsq
    have hmul := DInterval.mem_mul mem_phi0DI hmem_e
    have hpdf_eq :
        gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2 / ((2 : Nat) : ℝ))) = gaussianPDFReal 0 1 u := by
      rw [gaussianPDFReal_std_eq u]
      congr 2
      push_cast
      ring
    rwa [hpdf_eq] at hmul

private theorem gaussHalfIntLoop_mem {u2 : DInterval} {u : ℝ} (hu2 : u2.mem (u ^ 2))
    (rem k : Nat) {uPow : DInterval} {d2kFact : Nat} {acc : DInterval} {accVal : ℝ}
    (huPow : uPow.mem (u ^ (2 * k + 1)))
    (hd : d2kFact = 2 ^ k * k.factorial)
    (hacc : acc.mem accVal) :
    let res := gaussHalfIntLoop u2 rem k uPow d2kFact acc
    res.1.mem
      (accVal + ∑ j ∈ Finset.Ico k (k + rem),
        (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 : ℝ) ^ j * (j.factorial : ℝ) * (2 * j + 1 : ℝ))) ∧
    res.2.1.mem (u ^ (2 * (k + rem) + 1)) ∧
    res.2.2 = 2 ^ (k + rem) * (k + rem).factorial := by
  induction rem generalizing k uPow d2kFact acc accVal with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [gaussHalfIntLoop] using hacc
    · simpa [gaussHalfIntLoop] using huPow
    · simpa [gaussHalfIntLoop] using hd
  | succ rem' ih =>
    unfold gaussHalfIntLoop
    have hden_pos : 1 ≤ Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1) := by
      change 1 ≤ d2kFact * (2 * k + 1)
      rw [hd]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 1 ≤ k.factorial := Nat.factorial_pos k
      have h3 : 1 ≤ 2 * k + 1 := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hden_cast :
        ((Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1) : Nat) : ℝ) =
          (2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ) := by
      change ((d2kFact * (2 * k + 1) : Nat) : ℝ) = _
      rw [hd]
      push_cast
      ring
    have ht :
        (DInterval.divNat uPow (Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1))).mem
          (u ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) := by
      have h0 := DInterval.mem_divNat huPow hden_pos
      rwa [hden_cast] at h0
    have hterm :
        DInterval.mem
          (if Nat.beq (Nat.mod k 2) 0 then
             DInterval.divNat uPow (Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1))
           else
             DInterval.neg (DInterval.divNat uPow (Nat.mul d2kFact (Nat.add (Nat.mul 2 k) 1))))
          ((-1 : ℝ) ^ k * u ^ (2 * k + 1) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) := by
      change DInterval.mem (if Nat.beq (k % 2) 0 then _ else _) _
      by_cases hmod : k % 2 = 0
      · simp only [nat_beq_true' hmod, ↓reduceIte]
        have h1 : (-1 : ℝ) ^ k = 1 := (Nat.even_iff.mpr hmod).neg_one_pow
        rw [h1, one_mul]
        exact ht
      · simp only [nat_beq_false' hmod, Bool.false_eq_true, ↓reduceIte]
        have h1 : (-1 : ℝ) ^ k = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        have hn := DInterval.mem_neg ht
        have heq :
            -(u ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ))) =
              (-1 : ℝ) ^ k * u ^ (2 * k + 1) /
                ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) := by
          rw [h1]; ring
        rwa [heq] at hn
    have hacc' := DInterval.mem_add hacc hterm
    have huPow' : (DInterval.mul uPow u2).mem (u ^ (2 * (k + 1) + 1)) := by
      have hp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hp, pow_add]
      exact DInterval.mem_mul huPow hu2
    have hd' : Nat.mul d2kFact (Nat.mul 2 (Nat.add k 1)) = 2 ^ (k + 1) * (k + 1).factorial := by
      change d2kFact * (2 * (k + 1)) = _
      rw [hd, Nat.pow_succ, Nat.factorial_succ]
      ring
    have hrec := ih (k := Nat.add k 1) huPow' hd' hacc'
    have hk1 : Nat.add k 1 = k + 1 := rfl
    have hbound : k + 1 + rem' = k + (rem' + 1) := by omega
    dsimp only at hrec ⊢
    rw [hk1] at hrec ⊢
    rw [hbound] at hrec
    refine ⟨?_, hrec.2.1, hrec.2.2⟩
    have hsum := Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := k + (rem' + 1)) (by omega)
      (fun j => (-1 : ℝ) ^ j * u ^ (2 * j + 1) /
        ((2 : ℝ) ^ j * (j.factorial : ℝ) * (2 * j + 1 : ℝ)))
    rw [hsum]
    have heq :
        accVal + ((-1 : ℝ) ^ k * u ^ (2 * k + 1) /
              ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * u ^ (2 * j + 1) /
                ((2 : ℝ) ^ j * (j.factorial : ℝ) * (2 * j + 1 : ℝ))) =
          accVal + (-1 : ℝ) ^ k * u ^ (2 * k + 1) /
              ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * k + 1 : ℝ)) +
            ∑ j ∈ Finset.Ico (k + 1) (k + (rem' + 1)),
              (-1 : ℝ) ^ j * u ^ (2 * j + 1) /
                ((2 : ℝ) ^ j * (j.factorial : ℝ) * (2 * j + 1 : ℝ)) := by ring
    rw [heq]
    exact hrec.1

private theorem gaussHalfIntLoop_pair_mem {uI : DInterval} {u : ℝ} (hu : uI.mem u) (m : Nat) :
    let res := gaussHalfIntLoop (DInterval.sq uI) (Nat.mul 2 m) 0 uI 1 DInterval.zero
    res.1.mem (gaussHalfIntPoly (2 * m) u) ∧
    (DInterval.add res.1
      (DInterval.divNat res.2.1 (Nat.mul res.2.2 (Nat.add (Nat.mul 4 m) 1)))).mem
      (gaussHalfIntPoly (2 * m + 1) u) := by
  have h := gaussHalfIntLoop_mem (d2kFact := 1) (accVal := 0) (DInterval.mem_sq hu) (Nat.mul 2 m) 0
    (by simpa using hu) (by simp) DInterval.mem_zero
  dsimp only at h ⊢
  have hm_eq : Nat.mul 2 m = 2 * m := rfl
  rw [hm_eq, zero_add, zero_add, ← Finset.range_eq_Ico] at h
  rcases h with ⟨hlo, huPow, hd⟩
  refine ⟨hlo, ?_⟩
  have hden_pos : 1 ≤ Nat.mul (gaussHalfIntLoop (DInterval.sq uI) (2 * m) 0 uI 1 DInterval.zero).2.2
      (Nat.add (Nat.mul 4 m) 1) := by
    change 1 ≤ _ * (4 * m + 1)
    rw [hd]
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
    have h2 : 1 ≤ (2 * m).factorial := Nat.factorial_pos (2 * m)
    have h3 : 1 ≤ 4 * m + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hdiv := DInterval.mem_divNat huPow hden_pos
  have hden_cast :
      ((Nat.mul (gaussHalfIntLoop (DInterval.sq uI) (2 * m) 0 uI 1 DInterval.zero).2.2
        (Nat.add (Nat.mul 4 m) 1) : Nat) : ℝ) =
        (2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) * (2 * (2 * m) + 1 : ℝ) := by
    change ((_ * (4 * m + 1) : Nat) : ℝ) = _
    rw [hd]
    have h4 : (4 * m + 1 : Nat) = 2 * (2 * m) + 1 := by omega
    rw [h4]
    push_cast
    ring
  rw [hden_cast] at hdiv
  have hterm :
      (DInterval.divNat (gaussHalfIntLoop (DInterval.sq uI) (2 * m) 0 uI 1 DInterval.zero).2.1
        (Nat.mul (gaussHalfIntLoop (DInterval.sq uI) (2 * m) 0 uI 1 DInterval.zero).2.2
          (Nat.add (Nat.mul 4 m) 1))).mem
        ((-1 : ℝ) ^ (2 * m) * u ^ (2 * (2 * m) + 1) /
          ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) * (2 * (2 * m) + 1 : ℝ))) := by
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [h1, one_mul]
    exact hdiv
  have hadd := DInterval.mem_add hlo hterm
  unfold gaussHalfIntPoly
  rw [Finset.sum_range_succ]
  simpa [hm_eq] using hadd

private theorem gaussianCDF_eq_half_add_integral (z : ℝ) :
    gaussianCDF z =
      1 / 2 + gaussianPDFReal 0 1 0 * ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2 / 2)) := by
  have hsub := gaussianCDF_sub_eq_integral 0 z
  rw [gaussianCDF_zero_eq_half] at hsub
  have hpdf : (fun s : ℝ => gaussianPDFReal 0 1 s) =
      fun s : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(s ^ 2 / 2)) := by
    funext s
    simpa [neg_div] using gaussianPDFReal_std_eq s
  rw [hpdf, intervalIntegral.integral_const_mul] at hsub
  linarith

theorem mem_gaussCDFNonnegChecked {uI out : DInterval} {u : ℝ}
    (h : gaussCDFNonnegChecked uI = some out) (hu : uI.mem u) :
    out.mem (gaussianCDF u) := by
  unfold gaussCDFNonnegChecked at h
  obtain ⟨hg, h⟩ := option_ite_bind_some' h
  rw [Bool.and_eq_true] at hg
  have hlo0 : 0 ≤ uI.lo.toReal := (DInterval.nonnegGuard_iff uI).mp hg.1
  have hu0 : 0 ≤ u := hlo0.trans hu.1
  by_cases h72 : SInt.ble uI.hi (DInterval.ofURat ⟨7, 2⟩).hi = true
  · simp only [h72, ↓reduceIte, Option.some.injEq] at h
    subst h
    set m := gaussHalfIntOrder uI.hi
    have hpair := gaussHalfIntLoop_pair_mem hu m
    dsimp only at hpair
    rcases hpair with ⟨hloInt_mem, hhiInt_mem⟩
    set res := gaussHalfIntLoop (DInterval.sq uI) (Nat.mul 2 m) 0 uI 1 DInterval.zero
    set loPos : DInterval := ⟨SInt.maxZero res.1.lo, SInt.maxZero res.1.hi⟩
    set hiInt := DInterval.add res.1 (DInterval.divNat res.2.1 (Nat.mul res.2.2 (Nat.add (Nat.mul 4 m) 1)))
    have hloPos_mem : loPos.mem (max 0 (gaussHalfIntPoly (2 * m) u)) := by
      dsimp [loPos]
      refine ⟨?_, ?_⟩
      · rw [SInt.toReal_maxZero]
        exact max_le_max_left 0 hloInt_mem.1
      · rw [SInt.toReal_maxZero]
        exact max_le_max_left 0 hloInt_mem.2
    have hhalf_mem : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have hlo_comb := DInterval.mem_add hhalf_mem (DInterval.mem_mul mem_phi0DI hloPos_mem)
    have hhi_comb := DInterval.mem_add hhalf_mem (DInterval.mem_mul mem_phi0DI hhiInt_mem)
    refine ⟨?_, ?_⟩
    · -- Lower bound: `loCDF ≤ gaussianCDF u`
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..u, Real.exp (-(s ^ 2 / 2)) :=
        intervalIntegral.integral_nonneg hu0 fun s _ => (Real.exp_pos _).le
      have hmax_le_int :
          max 0 (gaussHalfIntPoly (2 * m) u) ≤
            ∫ s in (0 : ℝ)..u, Real.exp (-(s ^ 2 / 2)) :=
        max_le hint_nn (gaussHalfIntPoly_two_mul_le_integral m hu0)
      have hcdf_lo :
          1 / 2 + gaussianPDFReal 0 1 0 * max 0 (gaussHalfIntPoly (2 * m) u) ≤
            gaussianCDF u := by
        rw [gaussianCDF_eq_half_add_integral u]
        have hm := mul_le_mul_of_nonneg_left hmax_le_int (gaussianPDFReal_nonneg 0 1 0)
        linarith
      exact hlo_comb.1.trans hcdf_lo
    · -- Upper bound: `gaussianCDF u ≤ min 1 (...)`
      rw [SInt.toReal_min, DInterval.toReal_ofNat_hi, Nat.cast_one]
      refine le_min ?_ ?_
      · have h1 := gaussianCDF_neg u
        have h2 := gaussianCDF_nonneg (-u)
        linarith
      · have hint_le_poly :
            (∫ s in (0 : ℝ)..u, Real.exp (-(s ^ 2 / 2))) ≤
              gaussHalfIntPoly (2 * m + 1) u :=
          integral_le_gaussHalfIntPoly_two_mul_add_one m hu0
        have hcdf_hi :
            gaussianCDF u ≤
              1 / 2 + gaussianPDFReal 0 1 0 * gaussHalfIntPoly (2 * m + 1) u := by
          rw [gaussianCDF_eq_half_add_integral u]
          have hm := mul_le_mul_of_nonneg_left hint_le_poly (gaussianPDFReal_nonneg 0 1 0)
          linarith
        exact hcdf_hi.trans hhi_comb.2
  · have h72f : SInt.ble uI.hi (DInterval.ofURat ⟨7, 2⟩).hi = false :=
      Bool.eq_false_iff.mpr h72
    simp only [h72f, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hposG, h⟩ := option_ite_bind_some' h
    let uLoPt : DInterval := ⟨uI.lo, uI.lo⟩
    cases hpdf : gaussPDFChecked uLoPt with
    | none => rw [hpdf] at h; cases h
    | some pdfLo =>
      rw [hpdf] at h
      simp only [Option.some.injEq] at h
      subst h
      have hlo_pos : 0 < uI.lo.toReal := (DInterval.posGuard_iff uI).mp hposG
      have hLoPt_mem : uLoPt.mem uI.lo.toReal := ⟨le_rfl, le_rfl⟩
      have hLoPt_posG : uLoPt.posGuard = true := hposG
      have hpdf_mem := mem_gaussPDFChecked hpdf hLoPt_mem
      have htail_mem := DInterval.mem_divPos hLoPt_posG hpdf_mem hLoPt_mem
      have hsub_mem := DInterval.mem_sub (DInterval.mem_ofNat 1) htail_mem
      rw [Nat.cast_one] at hsub_mem
      refine ⟨?_, ?_⟩
      · have hmills := gaussianCDF_neg_le_mills hlo_pos
        have hneg_id := gaussianCDF_neg uI.lo.toReal
        have hcdf_lo : 1 - gaussianPDFReal 0 1 uI.lo.toReal / uI.lo.toReal ≤
            gaussianCDF uI.lo.toReal := by linarith
        exact (hsub_mem.1.trans hcdf_lo).trans (gaussianCDF_mono hu.1)
      · rw [DInterval.toReal_ofNat_hi, Nat.cast_one]
        have h1 := gaussianCDF_neg u
        have h2 := gaussianCDF_nonneg (-u)
        linarith

theorem mem_gaussCDFRat40DivSqrtChecked {num40 : SInt} {sqrtM out : DInterval} {m : ℝ}
    (h : gaussCDFRat40DivSqrtChecked num40 sqrtM = some out)
    (hposG : sqrtM.posGuard = true) (hm : sqrtM.mem m) :
    out.mem (gaussianCDF ((num40.toInt : ℝ) / 40 / m)) := by
  have hm_pos : 0 < m := DInterval.pos_of_posGuard hposG hm
  unfold gaussCDFRat40DivSqrtChecked at h
  by_cases hz : num40.mag = 0
  · simp only [nat_beq_true' hz, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hto0 : (num40.toInt : ℝ) = 0 := by
      cases num40 with
      | mk neg mag =>
        dsimp at hz
        subst hz
        simp [SInt.toInt]
    rw [hto0, zero_div, zero_div, gaussianCDF_zero_eq_half]
    have hmem := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
    have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
    rwa [heq] at hmem
  · simp only [nat_beq_false' hz, Bool.false_eq_true, ↓reduceIte] at h
    have hmag_mem : (DInterval.ofURat ⟨num40.mag, 40⟩).mem ((num40.mag : ℝ) / 40) := by
      have hm0 := DInterval.mem_ofURat (q := ⟨num40.mag, 40⟩) rfl
      simpa [URat.toReal] using hm0
    have hu_mem := DInterval.mem_divPos hposG hmag_mem hm
    cases hc : gaussCDFNonnegChecked (DInterval.divPos (DInterval.ofURat ⟨num40.mag, 40⟩) sqrtM) with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      have hc_mem := mem_gaussCDFNonnegChecked hc hu_mem
      cases hneg : num40.neg
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte, DInterval.letForce_eq,
          Option.some.injEq] at h
        subst h
        have hto : (num40.toInt : ℝ) = (num40.mag : ℝ) := by
          unfold SInt.toInt; simp [hneg]
        rwa [hto]
      · simp only [hneg, ↓reduceIte, DInterval.letForce_eq, Option.some.injEq] at h
        subst h
        have hto : (num40.toInt : ℝ) = -(num40.mag : ℝ) := by
          unfold SInt.toInt; simp [hneg]
        have harg : (num40.toInt : ℝ) / 40 / m = -((num40.mag : ℝ) / 40 / m) := by
          rw [hto]; ring
        rw [harg, gaussianCDF_neg]
        have hsub := DInterval.mem_sub (DInterval.mem_ofNat 1) hc_mem
        rwa [Nat.cast_one] at hsub

private theorem sint_abs_div40_mem (s : SInt) :
    (let absHI := DInterval.ofURat ⟨s.mag, 40⟩
     if s.neg then DInterval.neg absHI else absHI).mem ((s.toInt : ℝ) / 40) := by
  have habs : (DInterval.ofURat ⟨s.mag, 40⟩).mem ((s.mag : ℝ) / 40) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨s.mag, 40⟩) rfl
  by_cases hz : s.mag = 0
  · cases s with
    | mk neg mag =>
      dsimp at hz; subst hz
      cases neg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simpa [SInt.toInt] using habs
      · simpa [SInt.toInt] using DInterval.mem_neg habs
  · cases hneg : s.neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hto : (s.toInt : ℝ) = (s.mag : ℝ) := by unfold SInt.toInt; simp [hneg]
      rwa [hto]
    · simp only [↓reduceIte]
      have hto : (s.toInt : ℝ) = -(s.mag : ℝ) := by unfold SInt.toInt; simp [hneg]
      have hn := DInterval.mem_neg habs
      have heq : -((s.mag : ℝ) / 40) = (s.toInt : ℝ) / 40 := by rw [hto]; ring
      rwa [heq] at hn

private theorem evalDirectGridNode_sound {step40 n R40 H0 k : Nat}
    {sqrtN sqrtNm1 nSqrtN RI R2m1 : DInterval} {pVal nVal : SInt}
    (h : evalDirectGridNode step40 n R40 H0 k sqrtN sqrtNm1 nSqrtN RI R2m1 = some (pVal, nVal))
    (hsqrtN_pos : sqrtN.posGuard = true) (hsqrtN : sqrtN.mem (Real.sqrt (n : ℝ)))
    (hsqrtNm1_pos : sqrtNm1.posGuard = true) (hsqrtNm1 : sqrtNm1.mem (Real.sqrt ((n - 1 : ℕ) : ℝ)))
    (hnSqrtN : nSqrtN.mem ((n : ℝ) * Real.sqrt (n : ℝ)))
    (hRI : RI.mem ((R40 : ℝ) / 40))
    (hR2m1 : R2m1.mem (((R40 : ℝ) / 40) ^ 2 - 1)) :
    let Hk : ℝ := -(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)
    let R : ℝ := (R40 : ℝ) / 40
    predecessorGaussianTerm n Hk R ≤ pVal.toReal ∧
      -predecessorGaussianTerm n Hk R ≤ nVal.toReal := by
  unfold evalDirectGridNode at h
  dsimp only at h
  set H40 := SInt.sub (SInt.ofNatUnscaled (Nat.mul step40 k)) (SInt.ofNatUnscaled (Nat.mul 40 H0))
  set HmR40 := SInt.sub H40 (SInt.ofNatUnscaled R40)
  have hH40_real : (H40.toInt : ℝ) / 40 = -(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ) := by
    dsimp [H40]
    rw [SInt.toInt_sub, SInt.toInt_ofNatUnscaled, SInt.toInt_ofNatUnscaled]
    push_cast
    ring
  have hHmR40_real :
      (HmR40.toInt : ℝ) / 40 = (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) - (R40 : ℝ) / 40 := by
    dsimp [HmR40]
    rw [SInt.toInt_sub, SInt.toInt_ofNatUnscaled]
    push_cast
    rw [sub_div, hH40_real]
  cases hW : gaussCDFRat40DivSqrtChecked HmR40 sqrtNm1 with
  | none => rw [hW] at h; cases h
  | some cdfW =>
    cases hZ : gaussCDFRat40DivSqrtChecked H40 sqrtN with
    | none => rw [hW, hZ] at h; cases h
    | some cdfZ =>
      rw [hW, hZ] at h
      dsimp only at h
      have hcdfW_mem := mem_gaussCDFRat40DivSqrtChecked hW hsqrtNm1_pos hsqrtNm1
      have hcdfZ_mem := mem_gaussCDFRat40DivSqrtChecked hZ hsqrtN_pos hsqrtN
      rw [hHmR40_real] at hcdfW_mem
      rw [hH40_real] at hcdfZ_mem
      let pdfOpt : Option DInterval :=
        if Nat.beq H40.mag 0 then some phi0DI
        else gaussPDFChecked (DInterval.divPos (DInterval.ofURat ⟨H40.mag, 40⟩) sqrtN)
      have hpdf_sound : ∀ pdfZ : DInterval, pdfOpt = some pdfZ →
          pdfZ.mem (gaussianPDFReal 0 1
            ((-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) / Real.sqrt (n : ℝ))) := by
        intro pdfZ hp
        rw [← hH40_real]
        dsimp [pdfOpt] at hp
        by_cases hmag0 : H40.mag = 0
        · simp only [nat_beq_true' hmag0, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hto0 : (H40.toInt : ℝ) = 0 := by
            generalize H40 = s at hmag0 ⊢
            cases s with
            | mk neg mag => dsimp at hmag0; subst hmag0; simp [SInt.toInt]
          rw [hto0, zero_div, zero_div]
          exact mem_phi0DI
        · simp only [nat_beq_false' hmag0, Bool.false_eq_true, ↓reduceIte] at hp
          have hmag_mem : (DInterval.ofURat ⟨H40.mag, 40⟩).mem ((H40.mag : ℝ) / 40) := by
            simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨H40.mag, 40⟩) rfl
          have hu_mem := DInterval.mem_divPos hsqrtN_pos hmag_mem hsqrtN
          have hm_pos := mem_gaussPDFChecked hp hu_mem
          cases hneg : H40.neg
          · have hto : (H40.toInt : ℝ) = (H40.mag : ℝ) := by unfold SInt.toInt; simp [hneg]
            rwa [hto]
          · have hto : (H40.toInt : ℝ) = -(H40.mag : ℝ) := by
              unfold SInt.toInt; simp [hneg]
            have harg : (H40.toInt : ℝ) / 40 / Real.sqrt (n : ℝ) =
                -((H40.mag : ℝ) / 40 / Real.sqrt (n : ℝ)) := by rw [hto]; ring
            rw [harg, gaussianPDFReal_std_neg]
            exact hm_pos
      cases hp : pdfOpt with
      | none =>
        dsimp [pdfOpt] at hp
        rw [hp] at h; cases h
      | some pdfZ =>
        have hpdf_mem := hpdf_sound pdfZ hp
        dsimp [pdfOpt] at hp
        rw [hp] at h
        simp only [SInt.letForce_eq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hHI_mem :
            (let absHI := DInterval.ofURat ⟨H40.mag, 40⟩
             if H40.neg then DInterval.neg absHI else absHI).mem
               (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) := by
          rw [← hH40_real]
          exact sint_abs_div40_mem H40
        have ht1 := DInterval.mem_mul hnSqrtN (DInterval.mem_sub hcdfW_mem hcdfZ_mem)
        have ht2 := DInterval.mem_mul (DInterval.mem_mulNat n hRI) hpdf_mem
        have ht3 := DInterval.mem_mul
          (DInterval.mem_mul (DInterval.mem_divNat hHI_mem (by decide : 1 ≤ 2)) hR2m1) hpdf_mem
        have hGn_mem := DInterval.mem_add (DInterval.mem_add ht1 ht2) ht3
        have hGn_eq :
            (n : ℝ) * Real.sqrt (n : ℝ) *
                (gaussianCDF (((-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) - (R40 : ℝ) / 40) /
                    Real.sqrt ((n - 1 : ℕ) : ℝ)) -
                  gaussianCDF ((-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) / Real.sqrt (n : ℝ))) +
              (n : ℝ) * ((R40 : ℝ) / 40) *
                gaussianPDFReal 0 1
                  ((-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) / Real.sqrt (n : ℝ)) +
              (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) / ((2 : Nat) : ℝ) *
                (((R40 : ℝ) / 40) ^ 2 - 1) *
                gaussianPDFReal 0 1
                  ((-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) / Real.sqrt (n : ℝ)) =
            predecessorGaussianTerm n (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) ((R40 : ℝ) / 40) := by
          unfold predecessorGaussianTerm
          push_cast
          ring
        rw [hGn_eq] at hGn_mem
        refine ⟨hGn_mem.2, ?_⟩
        rw [SInt.toReal_negate]
        exact neg_le_neg hGn_mem.1

private theorem evalDirectGridMaxTree_sound (fuel start count step40 n R40 H0 : Nat)
    {sqrtN sqrtNm1 nSqrtN RI R2m1 : DInterval} {maxPos maxNeg : SInt}
    (h : evalDirectGridMaxTree fuel start count step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 =
      some (maxPos, maxNeg))
    (hsqrtN_pos : sqrtN.posGuard = true) (hsqrtN : sqrtN.mem (Real.sqrt (n : ℝ)))
    (hsqrtNm1_pos : sqrtNm1.posGuard = true) (hsqrtNm1 : sqrtNm1.mem (Real.sqrt ((n - 1 : ℕ) : ℝ)))
    (hnSqrtN : nSqrtN.mem ((n : ℝ) * Real.sqrt (n : ℝ)))
    (hRI : RI.mem ((R40 : ℝ) / 40))
    (hR2m1 : R2m1.mem (((R40 : ℝ) / 40) ^ 2 - 1)) :
    ∀ k : Nat, start ≤ k → k < start + count →
      predecessorGaussianTerm n (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) ((R40 : ℝ) / 40) ≤
          maxPos.toReal ∧
        -predecessorGaussianTerm n (-(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ)) ((R40 : ℝ) / 40) ≤
          maxNeg.toReal := by
  induction fuel generalizing start count maxPos maxNeg with
  | zero =>
    unfold evalDirectGridMaxTree at h
    by_cases hc0 : count = 0
    · simp [nat_beq_true' hc0] at h
    · simp only [nat_beq_false' hc0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc1 : count = 1
      · simp only [nat_beq_true' hc1, ↓reduceIte] at h
        intro k hk_lo hk_hi
        have hk_eq : k = start := by omega
        subst hk_eq
        exact evalDirectGridNode_sound h hsqrtN_pos hsqrtN hsqrtNm1_pos hsqrtNm1 hnSqrtN hRI hR2m1
      · simp [nat_beq_false' hc1] at h
  | succ fuel' ih =>
    unfold evalDirectGridMaxTree at h
    by_cases hc0 : count = 0
    · simp [nat_beq_true' hc0] at h
    · simp only [nat_beq_false' hc0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc1 : count = 1
      · simp only [nat_beq_true' hc1, ↓reduceIte] at h
        intro k hk_lo hk_hi
        have hk_eq : k = start := by omega
        subst hk_eq
        exact evalDirectGridNode_sound h hsqrtN_pos hsqrtN hsqrtNm1_pos hsqrtNm1 hnSqrtN hRI hR2m1
      · simp only [nat_beq_false' hc1, Bool.false_eq_true, ↓reduceIte] at h
        set half := Nat.div count 2
        have hhalf_def : half = count / 2 := rfl
        cases hL : evalDirectGridMaxTree fuel' start half step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 with
        | none => rw [hL] at h; cases h
        | some pairL =>
          cases hR : evalDirectGridMaxTree fuel' (Nat.add start half) (Nat.sub count half)
              step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 with
          | none => rw [hL, hR] at h; cases h
          | some pairR =>
            rcases pairL with ⟨pL, nL⟩
            rcases pairR with ⟨pR, nR⟩
            rw [hL, hR] at h
            simp only [SInt.letForce_eq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ihL := ih start half hL
            have ihR := ih (Nat.add start half) (Nat.sub count half) hR
            intro k hk_lo hk_hi
            rw [SInt.toReal_max, SInt.toReal_max]
            by_cases hk_mid : k < start + half
            · obtain ⟨hp, hn⟩ := ihL k hk_lo hk_mid
              exact ⟨hp.trans (le_max_left _ _), hn.trans (le_max_left _ _)⟩
            · have hk_ge : Nat.add start half ≤ k := by change start + half ≤ k; omega
              have hk_lt : k < Nat.add start half + Nat.sub count half := by
                change k < (start + half) + (count - half); omega
              obtain ⟨hp, hn⟩ := ihR k hk_ge hk_lt
              exact ⟨hp.trans (le_max_right _ _), hn.trans (le_max_right _ _)⟩

/-! ## 3. Global Threshold Bounds and End-to-End Row Soundness -/

theorem evalDirectSupportBoundsMesh_sound {m n R40 H0 : Nat} {Upos Uneg : SInt}
    (h : evalDirectSupportBoundsMesh m n R40 H0 = some (Upos, Uneg)) :
    2 ≤ n ∧ 1 ≤ (R40 : ℝ) / 40 ∧
      (∀ H : ℝ, predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ Upos.toReal) ∧
      (∀ H : ℝ, -predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ Uneg.toReal) := by
  unfold evalDirectSupportBoundsMesh at h
  obtain ⟨hcond, h⟩ := option_ite_bind_some' h
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨hm_b, hmod_b⟩, hth⟩
  have hm1 : 1 ≤ m := Nat.le_of_ble_eq_true hm_b
  have hmod0 : 40 % m = 0 := Nat.beq_eq.mp hmod_b
  let step40 := Nat.div 40 m
  let chordDiv := Nat.mul 8 (Nat.mul m m)
  have hstep_mul : step40 * m = 40 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmR_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
  have hstep_div : (step40 : ℝ) / 40 = 1 / (m : ℝ) := by
    have hmulR : (step40 : ℝ) * (m : ℝ) = 40 := by exact_mod_cast hstep_mul
    field_simp [hmR_ne]
    linarith
  have hchordDiv_ge1 : 1 ≤ chordDiv := by
    change 1 ≤ 8 * (m * m)
    nlinarith
  -- Unpack `checkDirectTailThresholdsNat`:
  unfold checkDirectTailThresholdsNat at hth
  simp only [Bool.and_eq_true] at hth
  rcases hth with ⟨⟨⟨⟨⟨hn2_b, hR40_b⟩, hH0_b⟩, h25n_b⟩, hR_le_H0_b⟩, hnm1_b⟩
  have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
  have hR40 : 40 ≤ R40 := Nat.le_of_ble_eq_true hR40_b
  have hH0_ge1 : 1 ≤ H0 := Nat.le_of_ble_eq_true hH0_b
  have h25n : 25 * n ≤ H0 * H0 := Nat.le_of_ble_eq_true h25n_b
  have hR_le_H0 : R40 ≤ 40 * H0 := Nat.le_of_ble_eq_true hR_le_H0_b
  have hnm1_sq : 40000 * (n - 1) ≤ (40 * H0 - R40) * (40 * H0 - R40) :=
    Nat.le_of_ble_eq_true hnm1_b
  let R : ℝ := (R40 : ℝ) / 40
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]
    have : (40 : ℝ) ≤ (R40 : ℝ) := by exact_mod_cast hR40
    linarith
  have hR2_ge1 : 0 ≤ R ^ 2 - 1 := by nlinarith
  have hH0_5n : 5 * Real.sqrt (n : ℝ) ≤ (H0 : ℝ) := by
    have hsq : (5 * Real.sqrt (n : ℝ)) ^ 2 ≤ (H0 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hreal : (25 : ℝ) * (n : ℝ) ≤ (H0 : ℝ) * (H0 : ℝ) := by exact_mod_cast h25n
      linarith
    have hH0_nn : (0 : ℝ) ≤ (H0 : ℝ) := Nat.cast_nonneg H0
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hH0_5nm1 : R + 5 * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ (H0 : ℝ) := by
    have hdiff_nn : 0 ≤ (H0 : ℝ) - R := by
      dsimp [R]
      have : (R40 : ℝ) ≤ 40 * (H0 : ℝ) := by exact_mod_cast hR_le_H0
      linarith
    have hsq : (5 * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ ((H0 : ℝ) - R) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (n - 1))]
      have hreal : (40000 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
          (((40 * H0 - R40 : ℕ) : ℝ)) * (((40 * H0 - R40 : ℕ) : ℝ)) := by
        exact_mod_cast hnm1_sq
      rw [Nat.cast_sub hR_le_H0, Nat.cast_mul, Nat.cast_ofNat] at hreal
      dsimp [R]
      linarith
    have hle : 5 * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ (H0 : ℝ) - R := by
      nlinarith [Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)]
    linarith
  -- Unpack `sqrtCheckedPos` and `gaussPDFChecked`:
  cases hsN : DInterval.sqrtCheckedPos (DInterval.ofNat n) with
  | none => rw [hsN] at h; cases h
  | some sqrtN =>
    cases hsNm1 : DInterval.sqrtCheckedPos (DInterval.ofNat (Nat.sub n 1)) with
    | none => rw [hsN, hsNm1] at h; cases h
    | some sqrtNm1 =>
      rw [hsN, hsNm1] at h
      dsimp only at h
      obtain ⟨hsqrtN_mem, hsqrtN_pos, _⟩ :=
        DInterval.mem_sqrtCheckedPos hsN (DInterval.mem_ofNat n)
      obtain ⟨hsqrtNm1_mem, hsqrtNm1_pos, _⟩ :=
        DInterval.mem_sqrtCheckedPos hsNm1 (DInterval.mem_ofNat (n - 1))
      let nSqrtN := DInterval.mulNat n sqrtN
      let RI := DInterval.ofURat ⟨R40, 40⟩
      let R2m1 := DInterval.sub (DInterval.sq RI) (DInterval.ofNat 1)
      have hnSqrtN_mem : nSqrtN.mem ((n : ℝ) * Real.sqrt (n : ℝ)) :=
        DInterval.mem_mulNat n hsqrtN_mem
      have hRI_mem : RI.mem R := by
        simpa [URat.toReal, R] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
      have hR2m1_mem : R2m1.mem (R ^ 2 - 1) := by
        simpa using DInterval.mem_sub (DInterval.mem_sq hRI_mem) (DInterval.mem_ofNat 1)
      -- Curvature `MnR` enclosure:
      let MnR :=
        DInterval.add
          (DInterval.add
            (DInterval.mul (DInterval.divNat sqrtN 4)
              (DInterval.ofURat ⟨Nat.sub (Nat.mul 2 n) 1, Nat.sub n 1⟩))
            (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) RI))
          (DInterval.divPos (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) R2m1) sqrtN)
      have hMnR_mem : MnR.mem (directSupportCurvM n R) := by
        have hrat1 : (DInterval.ofURat ⟨Nat.sub (Nat.mul 2 n) 1, Nat.sub n 1⟩).mem
            ((n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1) := by
          have hv : (⟨Nat.sub (Nat.mul 2 n) 1, Nat.sub n 1⟩ : URat).valid = true := by
            unfold URat.valid
            change Nat.ble 1 (n - 1) = true
            exact Nat.ble_eq_true_of_le (by omega)
          have hm := DInterval.mem_ofURat hv
          have heq : (⟨Nat.sub (Nat.mul 2 n) 1, Nat.sub n 1⟩ : URat).toReal =
              (n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1 := by
            change ((2 * n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = (n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1
            have hnm1_ne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hnm1_ne]
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n)]
            push_cast
            ring
          rwa [heq] at hm
        have h25_mem : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
          have hm := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
          have heq : (⟨2, 5⟩ : URat).toReal = (2 / 5 : ℝ) := by unfold URat.toReal; norm_num
          rwa [heq] at hm
        have hp1 := DInterval.mem_mul (DInterval.mem_divNat hsqrtN_mem (by decide : 1 ≤ 4)) hrat1
        have hp2 := DInterval.mem_mul h25_mem hRI_mem
        have hp3 := DInterval.mem_divPos hsqrtN_pos (DInterval.mem_mul h25_mem hR2m1_mem) hsqrtN_mem
        have hall := DInterval.mem_add (DInterval.mem_add hp1 hp2) hp3
        have heq_M :
            Real.sqrt (n : ℝ) / ((4 : Nat) : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1) +
              (2 / 5 : ℝ) * R + (2 / 5 : ℝ) * (R ^ 2 - 1) / Real.sqrt (n : ℝ) =
              directSupportCurvM n R := by
          unfold directSupportCurvM
          rw [abs_of_nonneg hR2_ge1]
          push_cast
          ring
        rwa [heq_M] at hall
      have hchord_le :
          directSupportCurvM n R / (chordDiv : ℝ) ≤ (DInterval.divNat MnR chordDiv).hi.toReal :=
        (DInterval.mem_divNat hMnR_mem hchordDiv_ge1).2
      let zH0 := DInterval.divPos (DInterval.ofNat H0) sqrtN
      cases hpdfH0 : gaussPDFChecked zH0 with
      | none => rw [hpdfH0] at h; cases h
      | some pdfH0 =>
        rw [hpdfH0] at h
        dsimp only at h
        have hzH0_mem := DInterval.mem_divPos hsqrtN_pos (DInterval.mem_ofNat H0) hsqrtN_mem
        have hpdfH0_mem := mem_gaussPDFChecked hpdfH0 hzH0_mem
        let tauI := DInterval.ofURat ⟨3, 10000000⟩
        let tailI :=
          DInterval.add
            (DInterval.mul nSqrtN tauI)
            (DInterval.mul
              (DInterval.add (DInterval.mulNat n RI)
                (DInterval.mul (DInterval.ofURat ⟨H0, 2⟩) R2m1))
              pdfH0)
        have htail_mem :
            tailI.mem
              ((n : ℝ) * Real.sqrt (n : ℝ) * (3 / 10000000 : ℝ) +
                ((n : ℝ) * R + (1 / 2 : ℝ) * (H0 : ℝ) * |R ^ 2 - 1|) *
                  gaussianPDFReal 0 1 ((H0 : ℝ) / Real.sqrt (n : ℝ))) := by
          have htau_mem : tauI.mem (3 / 10000000 : ℝ) := by
            have hm := DInterval.mem_ofURat (q := ⟨3, 10000000⟩) (by decide)
            have heq : (⟨3, 10000000⟩ : URat).toReal = (3 / 10000000 : ℝ) := by
              unfold URat.toReal; norm_num
            rwa [heq] at hm
          have hH02_mem : (DInterval.ofURat ⟨H0, 2⟩).mem ((1 / 2 : ℝ) * (H0 : ℝ)) := by
            have hm := DInterval.mem_ofURat (q := ⟨H0, 2⟩) rfl
            have heq : (⟨H0, 2⟩ : URat).toReal = (1 / 2 : ℝ) * (H0 : ℝ) := by
              unfold URat.toReal; push_cast; ring
            rwa [heq] at hm
          have ht := DInterval.mem_add
            (DInterval.mem_mul hnSqrtN_mem htau_mem)
            (DInterval.mem_mul
              (DInterval.mem_add (DInterval.mem_mulNat n hRI_mem)
                (DInterval.mem_mul hH02_mem hR2m1_mem))
              hpdfH0_mem)
          rwa [← abs_of_nonneg hR2_ge1] at ht
        let nodeCount := Nat.add (Nat.mul (Nat.mul 2 m) H0) 1
        have h2mH0_pos : 1 ≤ 2 * m * H0 := by nlinarith
        cases htree : evalDirectGridMaxTree 12 0 nodeCount step40 n R40 H0 sqrtN sqrtNm1 nSqrtN RI R2m1 with
        | none => rw [htree] at h; cases h
        | some pairMax =>
          rcases pairMax with ⟨maxPos, maxNeg⟩
          rw [htree] at h
          simp only [SInt.letForce_eq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hgrid0 := evalDirectGridMaxTree_sound 12 0 nodeCount step40 n R40 H0 htree
            hsqrtN_pos hsqrtN_mem hsqrtNm1_pos hsqrtNm1_mem hnSqrtN_mem hRI_mem hR2m1_mem
          have hgrid : ∀ k : Nat, k < 2 * m * H0 + 1 →
              predecessorGaussianTerm n (-(H0 : ℝ) + (k : ℝ) / (m : ℝ)) R ≤ maxPos.toReal ∧
                -predecessorGaussianTerm n (-(H0 : ℝ) + (k : ℝ) / (m : ℝ)) R ≤ maxNeg.toReal := by
            intro k hk
            have hg := hgrid0 k (Nat.zero_le _) (by change k < 0 + (2 * m * H0 + 1); omega)
            have hHk_eq : -(H0 : ℝ) + ((step40 : ℝ) / 40) * (k : ℝ) = -(H0 : ℝ) + (k : ℝ) / (m : ℝ) := by
              rw [hstep_div]; ring
            rwa [hHk_eq] at hg
          have hM_nn : 0 ≤ directSupportCurvM n R := by
            unfold directSupportCurvM
            positivity
          have hcell_cover : ∀ H : ℝ, H ∈ Icc (-(H0 : ℝ)) (H0 : ℝ) →
              ∃ idx : ℕ, idx < 2 * m * H0 ∧
                H ∈ Icc (-(H0 : ℝ) + (idx : ℝ) / (m : ℝ))
                        (-(H0 : ℝ) + ((idx + 1 : ℕ) : ℝ) / (m : ℝ)) := by
            intro H hH_in
            let idx : ℕ := min (2 * m * H0 - 1) ⌊(m : ℝ) * (H + (H0 : ℝ))⌋₊
            have hidx_lt : idx < 2 * m * H0 :=
              lt_of_le_of_lt (min_le_left _ _) (by omega)
            refine ⟨idx, hidx_lt, ?_, ?_⟩
            · have hnn : 0 ≤ (m : ℝ) * (H + (H0 : ℝ)) :=
                mul_nonneg hmR_pos.le (by linarith [hH_in.1])
              have hfl := Nat.floor_le hnn
              have hmin_le : (idx : ℝ) ≤ (⌊(m : ℝ) * (H + (H0 : ℝ))⌋₊ : ℝ) := by
                exact_mod_cast min_le_right _ _
              have hdiv_le : (idx : ℝ) / (m : ℝ) ≤ H + (H0 : ℝ) :=
                (div_le_iff₀ hmR_pos).mpr (by linarith)
              linarith
            · rcases le_total (2 * m * H0 - 1) ⌊(m : ℝ) * (H + (H0 : ℝ))⌋₊ with htop | hbot
              · have hidx_eq : idx + 1 = 2 * m * H0 := by
                  dsimp [idx]
                  rw [min_eq_left htop, Nat.sub_add_cancel h2mH0_pos]
                rw [hidx_eq]
                push_cast
                have h2H0 : (2 * (m : ℝ) * (H0 : ℝ)) / (m : ℝ) = 2 * (H0 : ℝ) := by
                  field_simp [hmR_ne]
                linarith [hH_in.2]
              · have hidx_eq : idx = ⌊(m : ℝ) * (H + (H0 : ℝ))⌋₊ := min_eq_right hbot
                have hlt_fl := Nat.lt_floor_add_one ((m : ℝ) * (H + (H0 : ℝ)))
                rw [← hidx_eq] at hlt_fl
                have hle_div : H + (H0 : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) / (m : ℝ) :=
                  (le_div_iff₀ hmR_pos).mpr (by push_cast; linarith)
                linarith
          refine ⟨hn2, hR_ge1, ?_, ?_⟩
          · -- Global bound on `predecessorGaussianTerm n H R`:
            intro H
            rw [SInt.toReal_max, SInt.toReal_add]
            by_cases hH_out : (H0 : ℝ) ≤ |H|
            · have htail := abs_predecessorGaussianTerm_le_tail hn2 (by linarith)
                hH0_5n hH0_5nm1 hH_out
              exact ((le_abs_self _).trans (htail.trans htail_mem.2)).trans (le_max_right _ _)
            · have hH_in : H ∈ Icc (-(H0 : ℝ)) (H0 : ℝ) := by
                have hlt : |H| < (H0 : ℝ) := lt_of_not_ge hH_out
                obtain ⟨h1, h2⟩ := abs_lt.mp hlt
                exact ⟨h1.le, h2.le⟩
              obtain ⟨idx, hidx_lt, hH_ab⟩ := hcell_cover H hH_in
              let a : ℝ := -(H0 : ℝ) + (idx : ℝ) / (m : ℝ)
              let b : ℝ := -(H0 : ℝ) + ((idx + 1 : ℕ) : ℝ) / (m : ℝ)
              have hab : a ≤ b := by
                dsimp [a, b]
                have hle_num : (idx : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by push_cast; linarith
                linarith [div_le_div_of_nonneg_right hle_num hmR_pos.le]
              have hba_eq : (b - a) ^ 2 / 8 = 1 / (chordDiv : ℝ) := by
                dsimp [a, b, chordDiv]
                change ((-(H0 : ℝ) + ((idx + 1 : ℕ) : ℝ) / (m : ℝ)) -
                  (-(H0 : ℝ) + (idx : ℝ) / (m : ℝ))) ^ 2 / 8 =
                  1 / ((8 * (m * m) : ℕ) : ℝ)
                push_cast
                field_simp [hmR_ne]
                ring
              have hch := chord_upper_of_abs_deriv2_le hab hH_ab hM_nn
                (fun u _ => hasDerivAt_predecessorGaussianTerm_H1 hn2 R u)
                (fun u _ => hasDerivAt_predecessorGaussianTerm_H2 hn2 R u)
                (fun u _ => abs_deriv2_H_predecessorGaussianTerm_le hn2 (by linarith) u)
              have hfa : predecessorGaussianTerm n a R ≤ maxPos.toReal :=
                (hgrid idx (by omega)).1
              have hfb : predecessorGaussianTerm n b R ≤ maxPos.toReal :=
                (hgrid (idx + 1) (by omega)).1
              have hmax_ab :
                  max (predecessorGaussianTerm n a R) (predecessorGaussianTerm n b R) ≤
                    maxPos.toReal := max_le hfa hfb
              have hMch :
                  directSupportCurvM n R * (b - a) ^ 2 / 8 =
                    directSupportCurvM n R / (chordDiv : ℝ) := by
                calc
                  directSupportCurvM n R * (b - a) ^ 2 / 8 =
                      directSupportCurvM n R * ((b - a) ^ 2 / 8) := by ring
                  _ = directSupportCurvM n R / (chordDiv : ℝ) := by rw [hba_eq]; ring
              rw [hMch] at hch
              exact (hch.trans (add_le_add hmax_ab hchord_le)).trans (le_max_left _ _)
          · -- Global bound on `-predecessorGaussianTerm n H R`:
            intro H
            rw [SInt.toReal_max, SInt.toReal_add]
            by_cases hH_out : (H0 : ℝ) ≤ |H|
            · have htail := abs_predecessorGaussianTerm_le_tail hn2 (by linarith)
                hH0_5n hH0_5nm1 hH_out
              exact ((neg_le_abs _).trans (htail.trans htail_mem.2)).trans (le_max_right _ _)
            · have hH_in : H ∈ Icc (-(H0 : ℝ)) (H0 : ℝ) := by
                have hlt : |H| < (H0 : ℝ) := lt_of_not_ge hH_out
                obtain ⟨h1, h2⟩ := abs_lt.mp hlt
                exact ⟨h1.le, h2.le⟩
              obtain ⟨idx, hidx_lt, hH_ab⟩ := hcell_cover H hH_in
              let a : ℝ := -(H0 : ℝ) + (idx : ℝ) / (m : ℝ)
              let b : ℝ := -(H0 : ℝ) + ((idx + 1 : ℕ) : ℝ) / (m : ℝ)
              have hab : a ≤ b := by
                dsimp [a, b]
                have hle_num : (idx : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by push_cast; linarith
                linarith [div_le_div_of_nonneg_right hle_num hmR_pos.le]
              have hba_eq : (b - a) ^ 2 / 8 = 1 / (chordDiv : ℝ) := by
                dsimp [a, b, chordDiv]
                change ((-(H0 : ℝ) + ((idx + 1 : ℕ) : ℝ) / (m : ℝ)) -
                  (-(H0 : ℝ) + (idx : ℝ) / (m : ℝ))) ^ 2 / 8 =
                  1 / ((8 * (m * m) : ℕ) : ℝ)
                push_cast
                field_simp [hmR_ne]
                ring
              have hch := chord_upper_of_abs_deriv2_le
                (f := fun u => -predecessorGaussianTerm n u R)
                (f₁ := fun u => -predecessorGaussianDerivH1 n R u)
                (f₂ := fun u => -predecessorGaussianDerivH2 n R u)
                hab hH_ab hM_nn
                (fun u _ => (hasDerivAt_predecessorGaussianTerm_H1 hn2 R u).neg)
                (fun u _ => (hasDerivAt_predecessorGaussianTerm_H2 hn2 R u).neg)
                (fun u _ => by
                  rw [abs_neg]
                  exact abs_deriv2_H_predecessorGaussianTerm_le hn2 (by linarith) u)
              have hfa : -predecessorGaussianTerm n a R ≤ maxNeg.toReal :=
                (hgrid idx (by omega)).2
              have hfb : -predecessorGaussianTerm n b R ≤ maxNeg.toReal :=
                (hgrid (idx + 1) (by omega)).2
              have hmax_ab :
                  max (-predecessorGaussianTerm n a R) (-predecessorGaussianTerm n b R) ≤
                    maxNeg.toReal := max_le hfa hfb
              have hMch :
                  directSupportCurvM n R * (b - a) ^ 2 / 8 =
                    directSupportCurvM n R / (chordDiv : ℝ) := by
                calc
                  directSupportCurvM n R * (b - a) ^ 2 / 8 =
                      directSupportCurvM n R * ((b - a) ^ 2 / 8) := by ring
                  _ = directSupportCurvM n R / (chordDiv : ℝ) := by rw [hba_eq]; ring
              rw [hMch] at hch
              exact (hch.trans (add_le_add hmax_ab hchord_le)).trans (le_max_left _ _)

theorem evalDirectSupportBounds_sound {n R40 H0 : Nat} {Upos Uneg : SInt}
    (h : evalDirectSupportBounds n R40 H0 = some (Upos, Uneg)) :
    2 ≤ n ∧ 1 ≤ (R40 : ℝ) / 40 ∧
      (∀ H : ℝ, predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ Upos.toReal) ∧
      (∀ H : ℝ, -predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ Uneg.toReal) :=
  evalDirectSupportBoundsMesh_sound h

private theorem checkDirectScaleExcess91Nat_sound {n : Nat}
    (h : checkDirectScaleExcess91Nat n = true) :
    2 ≤ n ∧ supportScaleExcess (n : ℝ) ≤ (91 / 1000 : ℝ) := by
  unfold checkDirectScaleExcess91Nat at h
  rw [Bool.and_eq_true] at h
  have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true h.1
  have hnat : 1000000 * (n * (n * n)) ≤ (n - 1) * ((1000 * n + 591) * (1000 * n + 591)) :=
    Nat.le_of_ble_eq_true h.2
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hreal :
      (1000000 : ℝ) * ((n : ℝ) * ((n : ℝ) * (n : ℝ))) ≤
        ((n : ℝ) - 1) * ((1000 * (n : ℝ) + 591) * (1000 * (n : ℝ) + 591)) := by
    have h0 :
        ((1000000 * (n * (n * n)) : ℕ) : ℝ) ≤
          (((n - 1) * ((1000 * n + 591) * (1000 * n + 591)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h0
    exact h0
  have hsq_le :
      (supportScale (n : ℝ)) ^ 2 ≤ ((1000 * (n : ℝ) + 591) / (1000 * (n : ℝ))) ^ 2 := by
    rw [supportScale_sq hnR1, div_pow, div_le_div_iff₀ hnm1_pos (by positivity)]
    linarith
  have hsn_le :
      supportScale (n : ℝ) ≤ (1000 * (n : ℝ) + 591) / (1000 * (n : ℝ)) := by
    have hpos_rhs : 0 ≤ (1000 * (n : ℝ) + 591) / (1000 * (n : ℝ)) := by positivity
    nlinarith [supportScale_pos hnR1]
  refine ⟨hn2, ?_⟩
  unfold supportScaleExcess
  have hmul := mul_le_mul_of_nonneg_left hsn_le hnR_pos.le
  have hcancel : (n : ℝ) * ((1000 * (n : ℝ) + 591) / (1000 * (n : ℝ))) = (n : ℝ) + 591 / 1000 := by
    field_simp [hnR_pos.ne']
  rw [hcancel] at hmul
  linarith

private theorem checkDirectBetaCapNat_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r b : URat} (h : checkDirectBetaCapNat r b = true)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal) :
    r.valid = true ∧ b.valid = true ∧ |signedSecondMoment P| ≤ b.toReal := by
  unfold checkDirectBetaCapNat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hr_val, hb_val⟩, hblt1⟩, hgap_nat⟩
  have hb_lt1 : b.toReal < 1 := by
    have hlt := URat.toReal_lt_of_ltVal hb_val (by decide) hblt1
    simpa [URat.toReal] using hlt
  have hb_mem : b.toReal ∈ Ico (0 : ℝ) 1 := ⟨b.toReal_nonneg, hb_lt1⟩
  have hbn_lt_bd : b.num < b.den := by
    change Nat.ble (b.num * 1 + 1) (1 * b.den) = true at hblt1
    have h0 := Nat.le_of_ble_eq_true hblt1
    omega
  have hbn2_le : b.num * b.num ≤ b.den * b.den := Nat.mul_le_mul hbn_lt_bd.le hbn_lt_bd.le
  have hnat := Nat.le_of_ble_eq_true hgap_nat
  have hstrict_nat :
      r.num * r.num * (b.den * b.den) * (b.den * b.den - b.num * b.num) <
        r.den * r.den * ((b.den * b.den + b.num * b.num) * (b.den * b.den + b.num * b.num)) := by
    change Nat.mul _ _ + 1 ≤ _ at hnat
    simpa [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] using hnat
  have hstrict_real :
      (r.num : ℝ) * (r.num : ℝ) * ((b.den : ℝ) * (b.den : ℝ)) *
          ((b.den : ℝ) * (b.den : ℝ) - (b.num : ℝ) * (b.num : ℝ)) <
        (r.den : ℝ) * (r.den : ℝ) *
          (((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)) *
            ((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ))) := by
    have h0 :
        (((r.num * r.num * (b.den * b.den) * (b.den * b.den - b.num * b.num)) : ℕ) : ℝ) <
          (((r.den * r.den * ((b.den * b.den + b.num * b.num) *
            (b.den * b.den + b.num * b.num))) : ℕ) : ℝ) := by
      exact_mod_cast hstrict_nat
    push_cast [Nat.cast_sub hbn2_le] at h0
    exact h0
  have hrd_pos : (0 : ℝ) < (r.den : ℝ) := r.den_pos_of_valid hr_val
  have hbd_pos : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hb_val
  have hgap : r.toReal ^ 2 * (1 - b.toReal ^ 2) < (1 + b.toReal ^ 2) ^ 2 := by
    unfold URat.toReal
    have hden_pos : 0 < (r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4 := by positivity
    rw [show ((r.num : ℝ) / (r.den : ℝ)) ^ 2 * (1 - ((b.num : ℝ) / (b.den : ℝ)) ^ 2) =
        ((r.num : ℝ) * (r.num : ℝ) * ((b.den : ℝ) * (b.den : ℝ)) *
          ((b.den : ℝ) * (b.den : ℝ) - (b.num : ℝ) * (b.num : ℝ))) /
          ((r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4) by field_simp [hrd_pos.ne', hbd_pos.ne']]
    rw [show (1 + ((b.num : ℝ) / (b.den : ℝ)) ^ 2) ^ 2 =
        ((r.den : ℝ) * (r.den : ℝ) *
          (((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)) *
            ((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)))) /
          ((r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4) by field_simp [hrd_pos.ne', hbd_pos.ne']]
    exact div_lt_div_of_pos_right hstrict_real hden_pos
  exact ⟨hr_val, hb_val, (hP.abs_signedSecondMoment_lt_of_rho_le hρ hb_mem hgap).le⟩

/-- Complete end-to-end soundness of `checkDirectSupportRowMesh`:
if `checkDirectSupportRowMesh m n r b R40 H0 = true`, then for any `StandardizedLaw P` with
`thirdAbsoluteMoment P ≤ r.toReal` attaining `optimalConstant n` at `(P, H)` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n`, every
`y ∈ (P : Measure ℝ).support` satisfies `|y| < (R40 : ℝ) / 40`. -/
theorem checkDirectSupportRowMesh_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m n R40 H0 : Nat} {r b : URat} {H : ℝ}
    (hcheck : checkDirectSupportRowMesh m n r b R40 H0 = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (R40 : ℝ) / 40 := by
  unfold checkDirectSupportRowMesh at hcheck
  cases hbnds : evalDirectSupportBoundsMesh m n R40 H0 with
  | none => rw [hbnds] at hcheck; cases hcheck
  | some pairU =>
    rcases pairU with ⟨Upos, Uneg⟩
    rw [hbnds] at hcheck
    obtain ⟨hn2, hR_ge1, hUpos, hUneg⟩ := evalDirectSupportBoundsMesh_sound hbnds
    unfold checkDirectSupportRowWithBounds at hcheck
    dsimp only at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨hex_b, hbeta_b⟩, _⟩, ⟨⟨⟨⟨⟨⟨hQ_b, hQ1_b⟩, hQ2_b⟩, hL_b⟩, hL1_b⟩, hmpos_b⟩, hmneg_b⟩⟩
    obtain ⟨_, he_le⟩ := checkDirectScaleExcess91Nat_sound hex_b
    obtain ⟨hr_val, hb_val, hb_cap⟩ := checkDirectBetaCapNat_sound hP hbeta_b hρ
    let R : ℝ := (R40 : ℝ) / 40
    let c : ℝ := 819 / 2000
    let e : ℝ := 91 / 1000
    have hc_pos : 0 < c := by norm_num [c]
    have hc_le : c ≤ optimalConstant n := by
      have hce : (4097 / 10000 : ℝ) < esseenConstant := certConstCE_lower
      dsimp [c]
      linarith
    have hc_curv : (1 / 5 : ℝ) - 3 * c < 0 := by norm_num [c]
    -- Interval memberships for `QR`, `Q1R`, `Q2R`, `LR`, `L1R`, `cQR`:
    have hrI := DInterval.mem_ofURat hr_val
    have hbI := DInterval.mem_ofURat hb_val
    have hRI : (DInterval.ofURat ⟨R40, 40⟩).mem R := by
      simpa [URat.toReal, R] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
    have hcI : (DInterval.ofURat ⟨819, 2000⟩).mem c := by
      have hm := DInterval.mem_ofURat (q := ⟨819, 2000⟩) (by decide)
      have heq : (⟨819, 2000⟩ : URat).toReal = c := by unfold URat.toReal; norm_num [c]
      rwa [heq] at hm
    have heI : (DInterval.ofURat ⟨91, 1000⟩).mem e := by
      have hm := DInterval.mem_ofURat (q := ⟨91, 1000⟩) (by decide)
      have heq : (⟨91, 1000⟩ : URat).toReal = e := by unfold URat.toReal; norm_num [e]
      rwa [heq] at hm
    have h32I : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
      have heq : (⟨3, 2⟩ : URat).toReal = (3 / 2 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have h25I : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
      have heq : (⟨2, 5⟩ : URat).toReal = (2 / 5 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have h12I : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have hR2 := DInterval.mem_sq hRI
    have hR3 := DInterval.mem_pow hRI 3
    have hQR_mem :
        (DInterval.add
          (DInterval.add
            (DInterval.add (DInterval.neg (DInterval.pow (DInterval.ofURat ⟨R40, 40⟩) 3))
              (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (DInterval.ofURat r))
                (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
            (DInterval.mulNat 3 (DInterval.mul (DInterval.ofURat b) (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨91, 1000⟩))).mem
          (directSupportPolyQ r.toReal b.toReal e R) := by
      have hm := DInterval.mem_add
        (DInterval.mem_add
          (DInterval.mem_add (DInterval.mem_neg hR3) (DInterval.mem_mul (DInterval.mem_mul h32I hrI) hR2))
          (DInterval.mem_mulNat 3 (DInterval.mem_mul hbI hRI)))
        (DInterval.mem_mul hrI heI)
      have heq :
          -(R ^ 3) + (3 / 2 : ℝ) * r.toReal * R ^ 2 + ((3 : Nat) : ℝ) * (b.toReal * R) +
              r.toReal * e =
            directSupportPolyQ r.toReal b.toReal e R := by
        unfold directSupportPolyQ; push_cast; ring
      rwa [heq] at hm
    have hQ1R_mem :
        (DInterval.add
          (DInterval.add (DInterval.neg (DInterval.mulNat 3 (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
            (DInterval.mulNat 3 (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mulNat 3 (DInterval.ofURat b))).mem
          (directSupportPolyQ1 r.toReal b.toReal R) := by
      have hm := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 3 hR2))
          (DInterval.mem_mulNat 3 (DInterval.mem_mul hrI hRI)))
        (DInterval.mem_mulNat 3 hbI)
      have heq :
          -(((3 : Nat) : ℝ) * R ^ 2) + ((3 : Nat) : ℝ) * (r.toReal * R) + ((3 : Nat) : ℝ) * b.toReal =
            directSupportPolyQ1 r.toReal b.toReal R := by
        unfold directSupportPolyQ1; push_cast; ring
      rwa [heq] at hm
    have hQ2R_mem :
        (DInterval.add (DInterval.neg (DInterval.mulNat 6 (DInterval.ofURat ⟨R40, 40⟩)))
          (DInterval.mulNat 3 (DInterval.ofURat r))).mem
          (directSupportPolyQ2 r.toReal R) := by
      have hm := DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 6 hRI))
        (DInterval.mem_mulNat 3 hrI)
      have heq : -(((6 : Nat) : ℝ) * R) + ((3 : Nat) : ℝ) * r.toReal =
          directSupportPolyQ2 r.toReal R := by
        unfold directSupportPolyQ2; push_cast; ring
      rwa [heq] at hm
    have hLR_mem := DInterval.mem_add
      (DInterval.mem_mul h25I
        (DInterval.mem_add (DInterval.mem_add (DInterval.mem_divNat hR2 (by decide : 1 ≤ 2)) h12I) heI))
      (DInterval.mem_mul hcI hQ1R_mem)
    have hLR_eq :
        (2 / 5 : ℝ) * (R ^ 2 / ((2 : Nat) : ℝ) + 1 / 2 + e) + c * directSupportPolyQ1 r.toReal b.toReal R =
          directSupportPolyL c r.toReal b.toReal e R := by
      unfold directSupportPolyL; push_cast; rfl
    rw [hLR_eq] at hLR_mem
    have hL1R_mem := DInterval.mem_add (DInterval.mem_mul h25I hRI) (DInterval.mem_mul hcI hQ2R_mem)
    have hL1R_eq :
        (2 / 5 : ℝ) * R + c * directSupportPolyQ2 r.toReal R = directSupportPolyL1 c r.toReal R := rfl
    rw [hL1R_eq] at hL1R_mem
    have hcQR_mem := DInterval.mem_mul hcI hQR_mem
    have hQ_neg : directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ_b
      rw [SInt.toReal_zero] at hlt
      exact hQR_mem.2.trans_lt hlt
    have hQ1_neg : directSupportPolyQ1 r.toReal b.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ1_b
      rw [SInt.toReal_zero] at hlt
      exact hQ1R_mem.2.trans_lt hlt
    have hQ2_neg : directSupportPolyQ2 r.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ2_b
      rw [SInt.toReal_zero] at hlt
      exact hQ2R_mem.2.trans_lt hlt
    have hL_neg : directSupportPolyL c r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL_b
      rw [SInt.toReal_zero] at hlt
      exact hLR_mem.2.trans_lt hlt
    have hL1_neg : directSupportPolyL1 c r.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL1_b
      rw [SInt.toReal_zero] at hlt
      exact hL1R_mem.2.trans_lt hlt
    have hmpos_neg : Upos.toReal + c * directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmpos_b
      rw [SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2]
    have hmneg_neg : Uneg.toReal + c * directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmneg_b
      rw [SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2]
    exact direct_gaussian_support_abs_lt hP hn2 hA hC.le hmax hc_pos hc_le hρ hb_cap he_le
      hR_ge1 hQ_neg hQ1_neg hQ2_neg hL_neg hL1_neg hc_curv hUpos hUneg hmpos_neg hmneg_neg hy

/-- Soundness of `checkDirectSupportRow` (default `m = 10` specialization of
`checkDirectSupportRowMesh_sound`). -/
theorem checkDirectSupportRow_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n R40 H0 : Nat} {r b : URat} {H : ℝ}
    (hcheck : checkDirectSupportRow n r b R40 H0 = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (R40 : ℝ) / 40 :=
  checkDirectSupportRowMesh_sound hP hcheck hA hC hmax hρ hy

end BerryEsseen
