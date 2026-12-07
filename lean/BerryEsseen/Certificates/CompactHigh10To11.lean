module

public import BerryEsseen.Analysis.FourierClosedRouteActual
public import BerryEsseen.Certificates.FourierIntervalBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compact Compensated High-Frequency Mesh Verifier for `n = 10` and `n = 11`

Certifies the four band high-frequency bounds required by the compact `9 → 10` and `10 → 11`
proofs directly from `FourierClosedRouteActual` and `FourierIntervalBounds` with **zero**
generated data modules:

- `n = 10`, `B0` (`ρ ≤ 11 / 10`, `|X| ≤ 23 / 10` a.e.):
  `√10 * fourierHighIntegral P 10 ≤ 69 / 200`
- `n = 10`, `BN` (`ρ ≤ 23 / 20`, `|X| ≤ 12 / 5` a.e.):
  `√10 * fourierHighIntegral P 10 ≤ 93 / 250`
- `n = 11`, `B0` (`ρ ≤ 11 / 10`, `|X| ≤ 23 / 10` a.e.):
  `√11 * fourierHighIntegral P 11 ≤ 69 / 200`
- `n = 11`, `BN` (`ρ ≤ 23 / 20`, `|X| ≤ 12 / 5` a.e.):
  `√11 * fourierHighIntegral P 11 ≤ 93 / 250`
-/

@[expose] public section

namespace BerryEsseen
namespace CompactHigh10To11

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

/-! ## 1. Computable `2^60` `DInterval` Enclosures on `[1 / 2, 25 / 8]` -/

@[inline] def ptH (s : SInt) : DInterval := ⟨s, s⟩

@[inline] def absSIntH (s : SInt) : SInt := ⟨false, s.mag⟩

/-- Upper `SInt` bound on `|y|` for any `y` enclosed by `I`. -/
@[inline] def absHiDI (I : DInterval) : SInt :=
  SInt.max (absSIntH I.lo) (absSIntH I.hi)

/-- Repeated squaring `xI ^ (2 ^ k)` with `letForce` at each step to prevent expression sharing blowup. -/
def iterSqDI : Nat → DInterval → DInterval
  | 0, xI => xI
  | k + 1, xI =>
    let sqI := DInterval.sq xI
    sqI.lo.letForce fun lo => sqI.hi.letForce fun hi => iterSqDI k ⟨lo, hi⟩

/-- Outward `DInterval` enclosure of `Real.exp (-x)` on `[0, 2 ^ k]` via
`exp (-x) = (exp (-(x / 2 ^ k))) ^ (2 ^ k)` and `DInterval.expNegUnitChecked`. -/
def expNegPow2Checked (k : Nat) (xI : DInterval) : Option DInterval :=
  match DInterval.expNegUnitChecked (DInterval.divNat xI (Nat.pow 2 k)) with
  | none => none
  | some eI => some (iterSqDI k eI)

/-- Lower `SInt` bound (`≥ 0`) on `fourierProfileQ zHi.toReal`. -/
def evalProfileQLoDI (a0I : DInterval) (zHi : SInt) : SInt :=
  let one := DInterval.ofNat 1
  if SInt.ble zHi (DInterval.ofNat 4).lo then
    SInt.maxZero
      (DInterval.sub (DInterval.ofURat ⟨1, 2⟩)
        (DInterval.mul (DInterval.ofURat ⟨62, 625⟩) (ptH zHi))).lo
  else if SInt.ble zHi DInterval.twoPiLoVal then
    let zSq := DInterval.sq (ptH zHi)
    if !zSq.posGuard then SInt.zero
    else
      match DInterval.sinCosChecked (ptH zHi) with
      | none => SInt.zero
      | some (_, cz) =>
        let numLo := SInt.maxZero (DInterval.sub one cz).lo
        SInt.maxZero (DInterval.divPos (DInterval.mul a0I (ptH numLo)) zSq).lo
  else
    SInt.zero

/-- Accumulates an upper `SInt` bound on `∑_{i=j}^{j+rem-1} m_u^i * W^{n - 1 - i}`. -/
def sumPowPairHiDI (rem j n : Nat) (muPt WPt : DInterval) (acc : SInt) : SInt :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let tHi := (DInterval.mul (DInterval.pow muPt j) (DInterval.pow WPt (n - 1 - j))).hi
    sumPowPairHiDI rem' (j + 1) n muPt WPt (SInt.add acc tHi)

/-- Evaluates an upper `SInt` bound on `∫_{u ∈ (aN/den, bN/den]} ‖compensatedCharDiff P n u‖ / u^3`
on a single dyadic cell. -/
def evalHighCellDI (aN bN den n : Nat) (rI a0I : DInterval)
    (dHi gHi sqGHi m4Hi m5Hi : SInt) : Option SInt :=
  if !(Nat.blt 0 aN && Nat.blt aN bN && Nat.blt 0 den) then none
  else
    let one := DInterval.ofNat 1
    let aI := DInterval.ofURat ⟨aN, den⟩
    let bI_u := DInterval.ofURat ⟨bN, den⟩
    let sqAI := DInterval.sq aI
    let sqBI := DInterval.sq bI_u
    if !(aI.posGuard && bI_u.posGuard && sqAI.posGuard && sqBI.posGuard) then none
    else
      let uI : DInterval := ⟨aI.lo, bI_u.hi⟩
      let midI := DInterval.ofURat ⟨aN + bN, 2 * den⟩
      let hwI := DInterval.ofURat ⟨bN - aN, 2 * den⟩
      if !(SInt.ble uI.hi DInterval.pi.lo && hwI.nonnegGuard) then none
      else
        let zHi := (DInterval.mul (ptH dHi) (ptH uI.hi)).hi
        let qLo := evalProfileQLoDI a0I zHi
        let mProfArg := SInt.maxZero
          (DInterval.sub one (DInterval.mulNat 2 (DInterval.mul (DInterval.sq (ptH uI.lo)) (ptH qLo)))).hi
        match DInterval.sqrtChecked ⟨SInt.zero, mProfArg⟩ with
        | none => none
        | some mProfI =>
        match DInterval.sinCosChecked uI with
        | none => none
        | some scU =>
        let sI := scU.1
        let cI := scU.2
        match DInterval.sinCosChecked midI with
        | none => none
        | some scM =>
        let cMid := scM.2
        match expNegPow2Checked 3 (DInterval.divNat (DInterval.sq midI) 2) with
        | none => none
        | some eMid =>
        match expNegPow2Checked 3 (DInterval.divNat (DInterval.sq uI) 2) with
        | none => none
        | some eUI =>
          let rm1_6 := DInterval.divNat (DInterval.sub rI one) 6
          let rm1_2 := DInterval.divNat (DInterval.sub rI one) 2
          let re1I := DInterval.add cI (DInterval.mul rm1_6 (DInterval.pow uI 3))
          let reSqHi := SInt.max (DInterval.sq cI).hi (DInterval.sq re1I).hi
          let anchArg := SInt.maxZero
            (DInterval.add ⟨SInt.zero, reSqHi⟩
              (DInterval.mul (DInterval.divNat (DInterval.pow uI 6) 36) (ptH gHi))).hi
          match DInterval.sqrtChecked ⟨SInt.zero, anchArg⟩ with
          | none => none
          | some mAnchI =>
            let muHi := SInt.min one.hi (SInt.min mProfI.hi mAnchI.hi)
            -- MVT enclosure of `compensatedRealGapA r u` around `mid = (a + b) / 2`:
            let d0I := DInterval.add (DInterval.neg sI) (DInterval.mul uI eUI)
            let d0AbsHi := absHiDI d0I
            let f0MidHi := absHiDI (DInterval.sub cMid eMid)
            let A0Hi := (DInterval.add ⟨SInt.zero, f0MidHi⟩ (DInterval.mul ⟨SInt.zero, d0AbsHi⟩ hwI)).hi
            let d1I := DInterval.add d0I (DInterval.mul rm1_2 (DInterval.sq uI))
            let d1AbsHi := absHiDI d1I
            let f1MidI := DInterval.sub (DInterval.add cMid (DInterval.mul rm1_6 (DInterval.pow midI 3))) eMid
            let f1MidHi := absHiDI f1MidI
            let A1Hi := (DInterval.add ⟨SInt.zero, f1MidHi⟩ (DInterval.mul ⟨SInt.zero, d1AbsHi⟩ hwI)).hi
            let AuHi := SInt.max A0Hi A1Hi
            -- `compensatedImagGapB` upper bound on `uI`:
            let buI := DInterval.divNat (DInterval.mul (ptH sqGHi) (DInterval.pow uI 3)) 6
            let b4_24 := (DInterval.divNat (DInterval.mul (ptH m4Hi) (DInterval.pow uI 4)) 24).hi
            let b5_120 := (DInterval.divNat (DInterval.mul (ptH m5Hi) (DInterval.pow uI 5)) 120).hi
            let minM45Hi := SInt.maxZero (SInt.min b4_24 b5_120)
            let oneSubEHi := SInt.maxZero (DInterval.sub one eUI).hi
            let BuHi := (DInterval.add ⟨SInt.zero, minM45Hi⟩
              (DInterval.mul ⟨SInt.zero, SInt.maxZero buI.hi⟩ ⟨SInt.zero, oneSubEHi⟩)).hi
            -- `compensatedTelescopeBound` upper bound on `uI`:
            let buHi := SInt.maxZero buI.hi
            let gExpHi := SInt.maxZero eUI.hi
            match DInterval.sqrtChecked (DInterval.add (DInterval.sq (ptH AuHi)) (DInterval.sq (ptH BuHi))) with
            | none => none
            | some abNormI =>
            match DInterval.sqrtChecked (DInterval.add one (DInterval.sq (ptH buHi))) with
            | none => none
            | some rad1bI =>
            match DInterval.sqrtChecked (DInterval.add one (DInterval.sq (DInterval.mulNat n (ptH buHi)))) with
            | none => none
            | some radNbI =>
              let WHi := (DInterval.mul (ptH gExpHi) (ptH rad1bI.hi)).hi
              let sPowHi := sumPowPairHiDI n 0 n (ptH muHi) (ptH WHi) SInt.zero
              let gnHi := (DInterval.pow (ptH gExpHi) n).hi
              let ch2 := (n * (n - 1)) / 2
              let tel1 := (DInterval.add
                (DInterval.mul (ptH abNormI.hi) (ptH sPowHi))
                (DInterval.mulNat ch2
                  (DInterval.mul (DInterval.sq (ptH buHi))
                    (DInterval.mul (ptH gnHi) (DInterval.pow (ptH rad1bI.hi) (n - 2)))))).hi
              let tel2 := (DInterval.add
                (DInterval.pow (ptH muHi) n)
                (DInterval.mul (ptH gnHi) (ptH radNbI.hi))).hi
              let capHi := SInt.maxZero (SInt.min tel1 tel2)
              let wtHi := SInt.maxZero
                (DInterval.divNat (DInterval.sub (DInterval.invPos sqAI) (DInterval.invPos sqBI)) 2).hi
              let cellHi := (DInterval.mul (ptH capHi) (ptH wtHi)).hi
              cellHi.letForce fun out => some out

/-- Balanced binary segment tree bounding `∫_{u ∈ (aN/den, bN/den]} ‖compensatedCharDiff P n u‖ / u^3`
across `2 ^ depth` uniform cells. -/
def evalHighSegTreeDI (depth aN bN den n : Nat) (rI a0I : DInterval)
    (dHi gHi sqGHi m4Hi m5Hi : SInt) : Option SInt :=
  match depth with
  | 0 => evalHighCellDI aN bN den n rI a0I dHi gHi sqGHi m4Hi m5Hi
  | d + 1 =>
    match evalHighSegTreeDI d (2 * aN) (aN + bN) (2 * den) n rI a0I dHi gHi sqGHi m4Hi m5Hi with
    | none => none
    | some lHi =>
    match evalHighSegTreeDI d (aN + bN) (2 * bN) (2 * den) n rI a0I dHi gHi sqGHi m4Hi m5Hi with
    | none => none
    | some rHi =>
      let tot := SInt.add lHi rHi
      tot.letForce fun out => some out

/-- Band-level moment/surrogate enclosures `(rI, a0I, zLo, dHi, gHi, sqGHi, m4Hi, m5Hi)`
for `checkEntireHighMeshDI`. -/
structure HighBandParamsDI where
  rI : DInterval
  a0I : DInterval
  zLo : SInt
  dHi : SInt
  gHi : SInt
  sqGHi : SInt
  m4Hi : SInt
  m5Hi : SInt

/-- Compute outward `DInterval` / `SInt` enclosures of the band parameters from `(R, r)`. -/
def computeHighBandParamsDI (R r : URat) : Option HighBandParamsDI :=
  cond (R.pos && r.pos && URat.leVal ⟨1, 1⟩ r && URat.leVal R ⟨3, 1⟩)
    (let one := DInterval.ofNat 1
     let rI := DInterval.ofURat r
     let RI := DInterval.ofURat R
     let denR := DInterval.add RI (DInterval.ofURat ⟨1, 2⟩)
     cond denR.posGuard
       (Option.bind DInterval.profileA0Checked fun a0I =>
        Option.bind (DInterval.sqrtChecked (DInterval.add (DInterval.sq rI) (DInterval.ofNat 8))) fun sqR8 =>
          let bI := DInterval.divNat (DInterval.sub sqR8 rI) 2
          cond bI.nonnegGuard
            (let zLo := bI.lo
             let dHi := SInt.maxZero (DInterval.add rI (ptH bI.hi)).hi
             let g1 := (DInterval.mul (DInterval.sub rI one) (DInterval.add rI (DInterval.ofURat ⟨5, 3⟩))).hi
             let g2 := (DInterval.sub (DInterval.sq rI) (DInterval.sq (ptH zLo))).hi
             let gHi := SInt.maxZero (SInt.min g1 g2)
             Option.bind (DInterval.sqrtChecked (ptH gHi)) fun sqGI =>
               let sqGHi := sqGI.hi
               let k4 := DInterval.divPos (DInterval.sq (DInterval.add RI one)) denR
               let m4Hi := SInt.maxZero (SInt.min
                 (DInterval.mul RI rI).hi
                 (DInterval.add one (DInterval.mul k4 (DInterval.sub rI one))).hi)
               let num5 := DInterval.add
                 (DInterval.add (DInterval.pow RI 3) (DInterval.mulNat 2 (DInterval.sq RI)))
                 (DInterval.add (DInterval.mulNat 3 RI) (DInterval.ofURat ⟨3, 2⟩))
               let k5 := DInterval.divPos num5 denR
               let m5Hi := SInt.maxZero (SInt.min
                 (DInterval.mul RI (ptH m4Hi)).hi
                 (DInterval.add one (DInterval.mul k5 (DInterval.sub rI one))).hi)
               some ⟨rI, a0I, zLo, dHi, gHi, sqGHi, m4Hi, m5Hi⟩)
            none)
       none)
    none

/-- Outward upper bound on `compensatedTailBound n (25 / 8) G` given `√G ≤ sqGHi.toReal`. -/
def evalHighTailDI (n : Nat) (sqGHi : SInt) : Option SInt :=
  let tI := DInterval.ofURat ⟨25, 8⟩
  let invTI := DInterval.ofURat ⟨8, 25⟩
  let nTI := DInterval.mulNat n tI
  cond nTI.posGuard
    (Option.bind (expNegPow2Checked 3 (DInterval.divNat (DInterval.sq tI) 2)) fun eT =>
      let tail1 := (DInterval.divNat (DInterval.sq invTI) 2).hi
      let eNTHi := (DInterval.pow eT n).hi
      let tail2a := DInterval.divPos ⟨SInt.zero, eNTHi⟩ nTI
      let tail2b := DInterval.add (DInterval.pow invTI 3)
        (DInterval.divNat (DInterval.mulNat n (ptH sqGHi)) 6)
      some (SInt.add tail1 (DInterval.mul tail2a tail2b).hi))
    none

/-- Outward upper bound on `√n * fourierHighIntegral P n` over `2 ^ depth` uniform cells
on `[1 / 2, 25 / 8]` plus the `[25 / 8, ∞)` compensated tail. -/
def evalEntireHighMeshDI (n depth : Nat) (R r : URat) : Option SInt :=
  cond (Nat.ble 2 n)
    (Option.bind (computeHighBandParamsDI R r) fun bp =>
     Option.bind (DInterval.sqrtChecked (DInterval.ofNat n)) fun sqNI =>
     Option.bind (evalHighSegTreeDI depth 4 25 8 n
       bp.rI bp.a0I bp.dHi bp.gHi bp.sqGHi bp.m4Hi bp.m5Hi) fun midSumHi =>
     Option.bind (evalHighTailDI n bp.sqGHi) fun tailHi =>
       let totHi := SInt.maxZero (SInt.add midSumHi tailHi)
       some (DInterval.mul (ptH sqNI.hi) (ptH totHi)).hi)
    none

/-- Complete executable verifier checking `√n * fourierHighIntegral P n ≤ target.toReal`
over `2 ^ depth` uniform cells on `[1 / 2, 25 / 8]` plus the `[25 / 8, ∞)` compensated tail. -/
def checkEntireHighMeshDI (n depth : Nat) (R r target : URat) : Bool :=
  target.valid &&
    match evalEntireHighMeshDI n depth R r with
    | none => false
    | some lhsHi => SInt.ble lhsHi (DInterval.ofURat target).lo

/-! ## 2. Real Soundness of `checkEntireHighMeshDI` -/

noncomputable section

private theorem guard_cond_eq_some {α : Type} {b : Bool} {t : Option α} {y : α}
    (h : cond b t none = some y) : b = true ∧ t = some y := by
  cases b <;> simp at h ⊢
  exact h

private theorem ptH_mem (s : SInt) : (ptH s).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem nonnegInterval_mem {s : SInt} {x : ℝ} (hx0 : 0 ≤ x) (h : x ≤ s.toReal) :
    (⟨SInt.zero, s⟩ : DInterval).mem x := by
  exact ⟨by dsimp; rw [SInt.toReal_zero]; exact hx0, h⟩

private theorem absSIntH_toReal (s : SInt) : (absSIntH s).toReal = |s.toReal| := by
  rcases s with ⟨neg, mag⟩
  cases neg <;>
    simp [absSIntH, SInt.toReal, SInt.toInt, abs_div, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) mag), abs_of_pos prawitzGridScale_pos]

private theorem abs_le_absHiDI {I : DInterval} {y : ℝ} (h : I.mem y) :
    |y| ≤ (absHiDI I).toReal := by
  unfold absHiDI
  rw [SInt.toReal_max, absSIntH_toReal, absSIntH_toReal, abs_le]
  exact ⟨by linarith [h.1, neg_le_abs I.lo.toReal, le_max_left |I.lo.toReal| |I.hi.toReal|],
         by linarith [h.2, le_abs_self I.hi.toReal, le_max_right |I.lo.toReal| |I.hi.toReal|]⟩

section IrreducibleHigh

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg
  DInterval.sqrtChecked DInterval.sinCosChecked DInterval.expNegUnitChecked
  DInterval.profileA0Checked DInterval.ofURat DInterval.ofNat DInterval.posGuard
  DInterval.nonnegGuard SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.add absHiDI ptH

private theorem iterSqDI_mem :
    ∀ (k : Nat) {xI : DInterval} {y : ℝ},
      xI.mem y → (iterSqDI k xI).mem (y ^ (Nat.pow 2 k))
  | 0, _, _, hx => by simpa [iterSqDI] using hx
  | k + 1, xI, y, hx => by
    unfold iterSqDI
    simp (config := { proj := false }) only [SInt.letForce]
    have hsq : (DInterval.sq xI).mem (y ^ 2) := DInterval.mem_sq hx
    have hrec := iterSqDI_mem k hsq
    have hpow : (y ^ 2) ^ (Nat.pow 2 k) = y ^ (Nat.pow 2 (k + 1)) := by
      rw [← pow_mul]
      congr 1
      change 2 * 2 ^ k = 2 ^ (k + 1)
      omega
    rwa [hpow] at hrec

private theorem mem_expNegPow2Checked {k : Nat} {xI out : DInterval} {x : ℝ}
    (h : expNegPow2Checked k xI = some out) (hx : xI.mem x) :
    out.mem (Real.exp (-x)) := by
  unfold expNegPow2Checked at h
  have hs1 : 1 ≤ Nat.pow 2 k := Nat.one_le_two_pow
  cases he : DInterval.expNegUnitChecked (DInterval.divNat xI (Nat.pow 2 k)) with
  | none => rw [he] at h; cases h
  | some eI =>
    rw [he] at h; injection h with h; subst h
    have hm := iterSqDI_mem k
      (DInterval.mem_expNegUnitChecked he (DInterval.mem_divNat hx hs1))
    have hcast : ((Nat.pow 2 k : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (Real.exp (-(x / ((Nat.pow 2 k : Nat) : ℝ)))) ^ (Nat.pow 2 k) = Real.exp (-x) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hcast]
    rwa [heq] at hm

attribute [local irreducible] expNegPow2Checked

private theorem evalProfileQLoDI_le {a0I : DInterval} (ha0 : a0I.mem fourierProfileA0)
    (zHi : SInt) :
    (evalProfileQLoDI a0I zHi).toReal ≤ fourierProfileQ zHi.toReal := by
  unfold evalProfileQLoDI
  dsimp only
  have hq_nn : 0 ≤ fourierProfileQ zHi.toReal := fourierProfileQ_nonneg _
  have hm4_lo : (DInterval.ofNat 4).lo.toReal = 4 := by
    simpa using DInterval.toReal_ofNat_lo 4
  by_cases h4 : SInt.ble zHi (DInterval.ofNat 4).lo = true
  · rw [h4]; simp only [↓reduceIte, SInt.toReal_maxZero]
    have hz4 : zHi.toReal ≤ 4 := by
      have := (SInt.ble_iff_toReal_le zHi (DInterval.ofNat 4).lo).mp h4
      linarith [hm4_lo]
    rw [fourierProfileQ_of_le_four hz4]
    refine max_le (by rw [← fourierProfileQ_of_le_four hz4]; exact hq_nn) ?_
    have h12 : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have h := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      norm_num [URat.toReal] at h ⊢; exact h
    have hkap : (DInterval.ofURat ⟨62, 625⟩).mem fourierProfileKappa := by
      have h := DInterval.mem_ofURat (q := ⟨62, 625⟩) (by decide)
      norm_num [URat.toReal, fourierProfileKappa] at h ⊢; exact h
    exact (DInterval.mem_sub h12 (DInterval.mem_mul hkap (ptH_mem zHi))).1
  · rw [Bool.eq_false_iff.mpr h4]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2pi : SInt.ble zHi DInterval.twoPiLoVal = true
    · rw [h2pi]; simp only [↓reduceIte]
      have hz_gt4 : 4 < zHi.toReal := by
        by_contra hle
        exact h4 ((SInt.ble_iff_toReal_le _ _).mpr (by linarith [hm4_lo, not_lt.mp hle]))
      have hz_le2pi : zHi.toReal ≤ 2 * Real.pi :=
        ((SInt.ble_iff_toReal_le _ _).mp h2pi).trans DInterval.twoPiLoVal_le_two_pi
      set zSq := DInterval.sq (ptH zHi)
      by_cases hzSq : zSq.posGuard = true
      · rw [hzSq]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hsc : DInterval.sinCosChecked (ptH zHi) with
        | none => simp [SInt.toReal_zero, hq_nn]
        | some sc =>
          rcases sc with ⟨_, cz⟩
          dsimp only
          rw [SInt.toReal_maxZero, fourierProfileQ_eq_mid_on_Icc ⟨hz_gt4.le, hz_le2pi⟩]
          refine max_le (by rw [← fourierProfileQ_eq_mid_on_Icc ⟨hz_gt4.le, hz_le2pi⟩]; exact hq_nn) ?_
          have hcz := (DInterval.mem_sinCosChecked hsc (ptH_mem zHi)).2
          set numLo := SInt.maxZero (DInterval.sub (DInterval.ofNat 1) cz).lo
          have hnum_le : numLo.toReal ≤ 1 - Real.cos zHi.toReal := by
            dsimp [numLo]; rw [SInt.toReal_maxZero]
            refine max_le (sub_nonneg.mpr (Real.cos_le_one _)) ?_
            have hm := DInterval.mem_sub (DInterval.mem_ofNat 1) hcz
            rw [Nat.cast_one] at hm; exact hm.1
          have hmul_m := DInterval.mem_mul ha0 (ptH_mem numLo)
          have hdiv_m := DInterval.mem_divPos hzSq hmul_m (DInterval.mem_sq (ptH_mem zHi))
          have hprod_le : fourierProfileA0 * numLo.toReal ≤
              fourierProfileA0 * (1 - Real.cos zHi.toReal) :=
            mul_le_mul_of_nonneg_left hnum_le fourierProfileA0_pos.le
          exact hdiv_m.1.trans (div_le_div_of_nonneg_right hprod_le (sq_nonneg _))
      · rw [Bool.eq_false_iff.mpr hzSq]; simp [SInt.toReal_zero, hq_nn]
    · rw [Bool.eq_false_iff.mpr h2pi]; simp [SInt.toReal_zero, hq_nn]

private theorem mvt_abs_le_on_Icc {f f' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, |f' x| ≤ M)
    {u : ℝ} (hu : u ∈ Icc a b) :
    |f u| ≤ |f ((a + b) / 2)| + M * ((b - a) / 2) := by
  set m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg (f' a)).trans (hf' a ⟨le_rfl, hab⟩)
  have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hf' x hx)
    hm_mem hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
  have hum : |u - m| ≤ (b - a) / 2 := by
    rw [abs_le]; dsimp [m]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmul : M * |u - m| ≤ M * ((b - a) / 2) := mul_le_mul_of_nonneg_left hum hM0
  have htri : |f u| - |f m| ≤ |f u - f m| := abs_sub_abs_le_abs_sub (f u) (f m)
  linarith

private theorem sumPowPairHiDI_sound :
    ∀ (rem j n : Nat) {mu W : ℝ} {muPt WPt : DInterval} (acc : SInt),
      0 ≤ mu → 0 ≤ W → muPt.mem mu → WPt.mem W →
      acc.toReal + (∑ k ∈ Finset.range rem, mu ^ (j + k) * W ^ (n - 1 - (j + k))) ≤
        (sumPowPairHiDI rem j n muPt WPt acc).toReal
  | 0, j, n, _, _, _, _, acc, _, _, _, _ => by
      simp [sumPowPairHiDI]
  | rem + 1, j, n, mu, W, muPt, WPt, acc, hmu0, hW0, hmu, hW => by
      unfold sumPowPairHiDI
      have ht_m := DInterval.mem_mul (DInterval.mem_pow hmu j)
        (DInterval.mem_pow hW (n - 1 - j))
      have ih := sumPowPairHiDI_sound rem (j + 1) n
        (SInt.add acc (DInterval.mul (DInterval.pow muPt j) (DInterval.pow WPt (n - 1 - j))).hi)
        hmu0 hW0 hmu hW
      rw [SInt.toReal_add] at ih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range rem, mu ^ (j + (k + 1)) * W ^ (n - 1 - (j + (k + 1)))) =
          ∑ k ∈ Finset.range rem, mu ^ (j + 1 + k) * W ^ (n - 1 - (j + 1 + k)) :=
        Finset.sum_congr rfl fun k _ => by ring_nf
      rw [hshift]
      linarith [ht_m.2, ih]

set_option maxRecDepth 20000 in
private theorem evalHighCellDI_sound {aN bN den n : Nat} {rI a0I : DInterval}
    {dHi gHi sqGHi m4Hi m5Hi out : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r D Z : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hn : 2 ≤ n) (hr : thirdAbsoluteMoment P ≤ r)
    (_hr1 : 1 ≤ r) (hrI : rI.mem r) (ha0I : a0I.mem fourierProfileA0)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hdHi : D ≤ dHi.toReal) (hdHi0 : 0 ≤ dHi.toReal)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hgHi : compensatedSkewCapG r Z ≤ gHi.toReal) (hg0 : 0 ≤ gHi.toReal)
    (hsqG : Real.sqrt gHi.toReal ≤ sqGHi.toReal)
    (hm4 : compensatedRadialM4 R r ≤ m4Hi.toReal) (_hm4_0 : 0 ≤ m4Hi.toReal)
    (hm5 : compensatedRadialM5 R r ≤ m5Hi.toReal) (_hm5_0 : 0 ≤ m5Hi.toReal)
    (hok : evalHighCellDI aN bN den n rI a0I dHi gHi sqGHi m4Hi m5Hi = some out) :
    (∫ u in Ioc ((aN : ℝ) / (den : ℝ)) ((bN : ℝ) / (den : ℝ)),
      ‖compensatedCharDiff P n u‖ / u ^ 3) ≤ out.toReal := by
  unfold evalHighCellDI at hok
  by_cases hg_ab : (Nat.blt 0 aN && Nat.blt aN bN && Nat.blt 0 den) = true
  · rw [hg_ab] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq] at hg_ab
    rcases hg_ab with ⟨⟨haN_pos, hab_lt⟩, hden_pos⟩
    set one := DInterval.ofNat 1
    set aUR : URat := ⟨aN, den⟩
    set bUR : URat := ⟨bN, den⟩
    set aI := DInterval.ofURat aUR
    set bI_u := DInterval.ofURat bUR
    set sqAI := DInterval.sq aI
    set sqBI := DInterval.sq bI_u
    by_cases hg_pg : (aI.posGuard && bI_u.posGuard && sqAI.posGuard && sqBI.posGuard) = true
    · rw [hg_pg] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true] at hg_pg
      rcases hg_pg with ⟨⟨⟨ha_pg, hb_pg⟩, hsqA_pg⟩, hsqB_pg⟩
      set uI : DInterval := ⟨aI.lo, bI_u.hi⟩
      set midI := DInterval.ofURat ⟨aN + bN, 2 * den⟩
      set hwI := DInterval.ofURat ⟨bN - aN, 2 * den⟩
      by_cases hg_pi : (SInt.ble uI.hi DInterval.pi.lo && hwI.nonnegGuard) = true
      · rw [hg_pi] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rw [Bool.and_eq_true] at hg_pi
        set zHi := (DInterval.mul (ptH dHi) (ptH uI.hi)).hi
        set qLo := evalProfileQLoDI a0I zHi
        set mProfArg := SInt.maxZero
          (DInterval.sub one (DInterval.mulNat 2 (DInterval.mul (DInterval.sq (ptH uI.lo)) (ptH qLo)))).hi
        cases hmProf : DInterval.sqrtChecked ⟨SInt.zero, mProfArg⟩ with
        | none => rw [hmProf] at hok; cases hok
        | some mProfI =>
        rw [hmProf] at hok; dsimp only at hok
        cases hscU : DInterval.sinCosChecked uI with
        | none => rw [hscU] at hok; cases hok
        | some scU =>
        rcases scU with ⟨sI, cI⟩
        rw [hscU] at hok; dsimp only at hok
        cases hscM : DInterval.sinCosChecked midI with
        | none => rw [hscM] at hok; cases hok
        | some scM =>
        rcases scM with ⟨_, cMid⟩
        rw [hscM] at hok; dsimp only at hok
        cases heMid : expNegPow2Checked 3 (DInterval.divNat (DInterval.sq midI) 2) with
        | none => rw [heMid] at hok; cases hok
        | some eMid =>
        rw [heMid] at hok; dsimp only at hok
        cases heUI : expNegPow2Checked 3 (DInterval.divNat (DInterval.sq uI) 2) with
        | none => rw [heUI] at hok; cases hok
        | some eUI =>
        rw [heUI] at hok; dsimp only at hok
        set rm1_6 := DInterval.divNat (DInterval.sub rI one) 6
        set rm1_2 := DInterval.divNat (DInterval.sub rI one) 2
        set re1I := DInterval.add cI (DInterval.mul rm1_6 (DInterval.pow uI 3))
        set reSqHi := SInt.max (DInterval.sq cI).hi (DInterval.sq re1I).hi
        set anchArg := SInt.maxZero
          (DInterval.add ⟨SInt.zero, reSqHi⟩
            (DInterval.mul (DInterval.divNat (DInterval.pow uI 6) 36) (ptH gHi))).hi
        cases hmAnch : DInterval.sqrtChecked ⟨SInt.zero, anchArg⟩ with
        | none => rw [hmAnch] at hok; cases hok
        | some mAnchI =>
        rw [hmAnch] at hok; dsimp only at hok
        set muHi := SInt.min one.hi (SInt.min mProfI.hi mAnchI.hi)
        set d0I := DInterval.add (DInterval.neg sI) (DInterval.mul uI eUI)
        set d0AbsHi := absHiDI d0I
        set f0MidHi := absHiDI (DInterval.sub cMid eMid)
        set A0Hi := (DInterval.add ⟨SInt.zero, f0MidHi⟩ (DInterval.mul ⟨SInt.zero, d0AbsHi⟩ hwI)).hi
        set d1I := DInterval.add d0I (DInterval.mul rm1_2 (DInterval.sq uI))
        set d1AbsHi := absHiDI d1I
        set f1MidI := DInterval.sub (DInterval.add cMid (DInterval.mul rm1_6 (DInterval.pow midI 3))) eMid
        set f1MidHi := absHiDI f1MidI
        set A1Hi := (DInterval.add ⟨SInt.zero, f1MidHi⟩ (DInterval.mul ⟨SInt.zero, d1AbsHi⟩ hwI)).hi
        set AuHi := SInt.max A0Hi A1Hi
        set buI := DInterval.divNat (DInterval.mul (ptH sqGHi) (DInterval.pow uI 3)) 6
        set b4_24 := (DInterval.divNat (DInterval.mul (ptH m4Hi) (DInterval.pow uI 4)) 24).hi
        set b5_120 := (DInterval.divNat (DInterval.mul (ptH m5Hi) (DInterval.pow uI 5)) 120).hi
        set minM45Hi := SInt.maxZero (SInt.min b4_24 b5_120)
        set oneSubEHi := SInt.maxZero (DInterval.sub one eUI).hi
        set BuHi := (DInterval.add ⟨SInt.zero, minM45Hi⟩
          (DInterval.mul ⟨SInt.zero, SInt.maxZero buI.hi⟩ ⟨SInt.zero, oneSubEHi⟩)).hi
        set buHi := SInt.maxZero buI.hi
        set gExpHi := SInt.maxZero eUI.hi
        cases habNorm : DInterval.sqrtChecked (DInterval.add (DInterval.sq (ptH AuHi)) (DInterval.sq (ptH BuHi))) with
        | none => rw [habNorm] at hok; cases hok
        | some abNormI =>
        rw [habNorm] at hok
        cases hrad1b : DInterval.sqrtChecked (DInterval.add one (DInterval.sq (ptH buHi))) with
        | none => rw [hrad1b] at hok; cases hok
        | some rad1bI =>
        rw [hrad1b] at hok
        cases hradNb : DInterval.sqrtChecked (DInterval.add one (DInterval.sq (DInterval.mulNat n (ptH buHi)))) with
        | none => rw [hradNb] at hok; cases hok
        | some radNbI =>
        rw [hradNb] at hok
        simp (config := { proj := false }) only [SInt.letForce] at hok
        injection hok with hok; subst hok
        -- Basic cell endpoint properties:
        set a : ℝ := (aN : ℝ) / (den : ℝ)
        set b : ℝ := (bN : ℝ) / (den : ℝ)
        have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
        have ha_pos : 0 < a := div_pos (by exact_mod_cast haN_pos) hden_r
        have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hab_lt.le) hden_r.le
        have haUR_v : aUR.valid = true := by dsimp [aUR, URat.valid]; exact Nat.ble_eq_true_of_le (by omega)
        have hbUR_v : bUR.valid = true := by dsimp [bUR, URat.valid]; exact Nat.ble_eq_true_of_le (by omega)
        have haI_m : aI.mem a := by simpa [a, aUR, URat.toReal] using DInterval.mem_ofURat haUR_v
        have hbI_m : bI_u.mem b := by simpa [b, bUR, URat.toReal] using DInterval.mem_ofURat hbUR_v
        have huI_hi_pi : uI.hi.toReal ≤ Real.pi :=
          ((SInt.ble_iff_toReal_le _ _).mp hg_pi.1).trans DInterval.mem_pi.1
        have ha_lo_pos : 0 < uI.lo.toReal := (DInterval.posGuard_iff aI).mp ha_pg
        have hmid_m : midI.mem ((a + b) / 2) := by
          have hv : (⟨aN + bN, 2 * den⟩ : URat).valid = true := by
            dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega)
          have hm := DInterval.mem_ofURat hv
          have heq : (⟨aN + bN, 2 * den⟩ : URat).toReal = (a + b) / 2 := by
            dsimp [URat.toReal, a, b]; push_cast; field_simp [hden_r.ne']
          rwa [heq] at hm
        have hhw_m : hwI.mem ((b - a) / 2) := by
          have hv : (⟨bN - aN, 2 * den⟩ : URat).valid = true := by
            dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega)
          have hm := DInterval.mem_ofURat hv
          have heq : (⟨bN - aN, 2 * den⟩ : URat).toReal = (b - a) / 2 := by
            dsimp [URat.toReal, a, b]
            push_cast [Nat.cast_sub hab_lt.le]; field_simp [hden_r.ne']
          rwa [heq] at hm
        have hrm1_6_m : rm1_6.mem ((r - 1) / 6) := by
          have hm := DInterval.mem_divNat (DInterval.mem_sub hrI (DInterval.mem_ofNat 1)) (by decide : 1 ≤ 6)
          rw [Nat.cast_one, Nat.cast_ofNat] at hm; exact hm
        have hrm1_2_m : rm1_2.mem ((r - 1) / 2) := by
          have hm := DInterval.mem_divNat (DInterval.mem_sub hrI (DInterval.mem_ofNat 1)) (by decide : 1 ≤ 2)
          rw [Nat.cast_one, Nat.cast_ofNat] at hm; exact hm
        -- MVT derivative bounds on `[a, b]`:
        have hderiv_On : ∀ x ∈ Icc a b,
            |(-Real.sin x + x * Real.exp (-x ^ 2 / 2))| ≤ d0AbsHi.toReal ∧
            |(-Real.sin x + x * Real.exp (-x ^ 2 / 2) + ((r - 1) / 2) * x ^ 2)| ≤ d1AbsHi.toReal := by
          intro x hx
          have hx_uI : uI.mem x := ⟨haI_m.1.trans hx.1, hx.2.trans hbI_m.2⟩
          obtain ⟨hsx, _⟩ := DInterval.mem_sinCosChecked hscU hx_uI
          have hsq2_x : (DInterval.divNat (DInterval.sq uI) 2).mem (x ^ 2 / 2) := by
            have hm := DInterval.mem_divNat (DInterval.mem_sq hx_uI) (by decide : 1 ≤ 2)
            rw [Nat.cast_ofNat] at hm; exact hm
          have hexp_x : eUI.mem (Real.exp (-x ^ 2 / 2)) := by
            have hm := mem_expNegPow2Checked heUI hsq2_x
            rwa [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at hm
          have hd0_x : d0I.mem (-Real.sin x + x * Real.exp (-x ^ 2 / 2)) :=
            DInterval.mem_add (DInterval.mem_neg hsx) (DInterval.mem_mul hx_uI hexp_x)
          have hd1_x : d1I.mem (-Real.sin x + x * Real.exp (-x ^ 2 / 2) + ((r - 1) / 2) * x ^ 2) :=
            DInterval.mem_add hd0_x (DInterval.mem_mul hrm1_2_m (DInterval.mem_sq hx_uI))
          exact ⟨abs_le_absHiDI hd0_x, abs_le_absHiDI hd1_x⟩
        have hcMid_m := (DInterval.mem_sinCosChecked hscM hmid_m).2
        have heMid_m : eMid.mem (Real.exp (-((a + b) / 2) ^ 2 / 2)) := by
          have hsq2 := DInterval.mem_divNat (DInterval.mem_sq hmid_m) (by decide : 1 ≤ 2)
          rw [Nat.cast_ofNat] at hsq2
          have hm := mem_expNegPow2Checked heMid hsq2
          rwa [show -(((a + b) / 2) ^ 2 / 2) = -((a + b) / 2) ^ 2 / 2 by ring] at hm
        have hf0_mid : |Real.cos ((a + b) / 2) - Real.exp (-((a + b) / 2) ^ 2 / 2)| ≤ f0MidHi.toReal :=
          abs_le_absHiDI (DInterval.mem_sub hcMid_m heMid_m)
        have hf1_mid : |Real.cos ((a + b) / 2) + (r - 1) * ((a + b) / 2) ^ 3 / 6 -
            Real.exp (-((a + b) / 2) ^ 2 / 2)| ≤ f1MidHi.toReal := by
          have hm := DInterval.mem_sub
            (DInterval.mem_add hcMid_m (DInterval.mem_mul hrm1_6_m (DInterval.mem_pow hmid_m 3))) heMid_m
          have heq : (r - 1) / 6 * ((a + b) / 2) ^ 3 = (r - 1) * ((a + b) / 2) ^ 3 / 6 := by ring
          rw [heq] at hm; exact abs_le_absHiDI hm
        have hA0_le : ∀ u ∈ Icc a b, |Real.cos u - Real.exp (-u ^ 2 / 2)| ≤ A0Hi.toReal := by
          intro u hu
          have hmvt := mvt_abs_le_on_Icc hab
            (fun x _ => by
              have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
                  (Real.exp (-x ^ 2 / 2) * (-x)) x := by
                have hq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
                  convert ((hasDerivAt_id' x).pow 2).neg.div_const 2 using 1; ring
                exact hq.exp
              convert (Real.hasDerivAt_cos x).sub hexp using 1; ring)
            (fun x hx => (hderiv_On x hx).1) hu
          have hdi := DInterval.mem_add
            (nonnegInterval_mem (abs_nonneg _) hf0_mid)
            (DInterval.mem_mul
              (nonnegInterval_mem ((abs_nonneg _).trans (hderiv_On a ⟨le_rfl, hab⟩).1) le_rfl)
              hhw_m)
          exact hmvt.trans hdi.2
        have hA1_le : ∀ u ∈ Icc a b,
            |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| ≤ A1Hi.toReal := by
          intro u hu
          have hmvt := mvt_abs_le_on_Icc hab
            (fun x _ => by
              have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
                  (Real.exp (-x ^ 2 / 2) * (-x)) x := by
                have hq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
                  convert ((hasDerivAt_id' x).pow 2).neg.div_const 2 using 1; ring
                exact hq.exp
              have hcub : HasDerivAt (fun t : ℝ => (r - 1) * t ^ 3 / 6) (((r - 1) / 2) * x ^ 2) x := by
                convert (((hasDerivAt_id' x).pow 3).const_mul (r - 1)).div_const 6 using 1; ring
              convert ((Real.hasDerivAt_cos x).add hcub).sub hexp using 1; ring)
            (fun x hx => (hderiv_On x hx).2) hu
          have hdi := DInterval.mem_add
            (nonnegInterval_mem (abs_nonneg _) hf1_mid)
            (DInterval.mem_mul
              (nonnegInterval_mem ((abs_nonneg _).trans (hderiv_On a ⟨le_rfl, hab⟩).2) le_rfl)
              hhw_m)
          exact hmvt.trans hdi.2
        -- Pointwise cap on `(a, b]`:
        set capHi := SInt.maxZero (SInt.min
          (DInterval.add
            (DInterval.mul (ptH abNormI.hi) (ptH (sumPowPairHiDI n 0 n (ptH muHi)
              (ptH (DInterval.mul (ptH gExpHi) (ptH rad1bI.hi)).hi) SInt.zero)))
            (DInterval.mulNat ((n * (n - 1)) / 2)
              (DInterval.mul (DInterval.sq (ptH buHi))
                (DInterval.mul (ptH (DInterval.pow (ptH gExpHi) n).hi)
                  (DInterval.pow (ptH rad1bI.hi) (n - 2)))))).hi
          (DInterval.add (DInterval.pow (ptH muHi) n)
            (DInterval.mul (ptH (DInterval.pow (ptH gExpHi) n).hi) (ptH radNbI.hi))).hi)
        have hcap_pt : ∀ u ∈ Ioc a b,
            ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ ≤ capHi.toReal := by
          intro u hu_ioc
          have hu_icc : u ∈ Icc a b := ⟨hu_ioc.1.le, hu_ioc.2⟩
          have hu_pos : 0 < u := ha_pos.trans hu_ioc.1
          have huI_m : uI.mem u := ⟨haI_m.1.trans hu_icc.1, hu_icc.2.trans hbI_m.2⟩
          have hu_0pi : u ∈ Icc (0 : ℝ) Real.pi := ⟨hu_pos.le, huI_m.2.trans huI_hi_pi⟩
          -- 1. Modulus bound `‖marginalCharFun P u‖ ≤ muHi.toReal`:
          have hm_act := hP.norm_marginalCharFun_le_actualModulusCap hu_0pi hr hD hZ0 hZ
          have hz_le : D * |u| ≤ zHi.toReal := by
            rw [abs_of_pos hu_pos]
            have h1 : D * u ≤ dHi.toReal * u := mul_le_mul_of_nonneg_right hdHi hu_pos.le
            have h2 : dHi.toReal * u ≤ dHi.toReal * uI.hi.toReal :=
              mul_le_mul_of_nonneg_left huI_m.2 hdHi0
            exact (h1.trans h2).trans (DInterval.mem_mul (ptH_mem dHi) (ptH_mem uI.hi)).2
          have hq_ge : qLo.toReal ≤ fourierProfileQ (D * |u|) := by
            rcases le_or_gt 0 (D * |u|) with hdu0 | hdu_neg
            · exact (evalProfileQLoDI_le ha0I zHi).trans
                (antitoneOn_fourierProfileQ hdu0 (hdu0.trans hz_le) hz_le)
            · have hz0 : 0 ≤ zHi.toReal :=
                (mul_nonneg hdHi0 (hu_pos.le.trans huI_m.2)).trans
                  (DInterval.mem_mul (ptH_mem dHi) (ptH_mem uI.hi)).2
              have hq_neg : fourierProfileQ (D * |u|) = 1 / 2 - fourierProfileKappa * (D * |u|) :=
                fourierProfileQ_of_le_four (by linarith)
              have hq_ge_0 : fourierProfileQ 0 ≤ fourierProfileQ (D * |u|) := by
                rw [fourierProfileQ_zero, hq_neg]
                have hkap0 : 0 ≤ fourierProfileKappa := by unfold fourierProfileKappa; norm_num
                nlinarith
              exact (evalProfileQLoDI_le ha0I zHi).trans
                ((antitoneOn_fourierProfileQ (le_refl 0) hz0 hz0).trans hq_ge_0)
          have hqLo_nn : 0 ≤ qLo.toReal := by
            unfold qLo evalProfileQLoDI; dsimp only; split_ifs <;>
              try simp [SInt.toReal_maxZero, SInt.toReal_zero]
            cases DInterval.sinCosChecked (ptH zHi) <;> simp [SInt.toReal_maxZero, SInt.toReal_zero]
          have hmProf_arg_ge : 1 - 2 * u ^ 2 * fourierProfileQ (D * |u|) ≤ mProfArg.toReal := by
            dsimp [mProfArg]; rw [SInt.toReal_maxZero]
            refine le_trans ?_ (le_max_right 0 _)
            have hu2_ge : uI.lo.toReal ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha_lo_pos.le huI_m.1 2
            have hmul_ge : uI.lo.toReal ^ 2 * qLo.toReal ≤ u ^ 2 * fourierProfileQ (D * |u|) :=
              mul_le_mul hu2_ge hq_ge hqLo_nn (sq_nonneg u)
            have hm := DInterval.mem_sub (DInterval.mem_ofNat 1)
              (DInterval.mem_mulNat 2 (DInterval.mem_mul (DInterval.mem_sq (ptH_mem uI.lo)) (ptH_mem qLo)))
            rw [Nat.cast_one, Nat.cast_ofNat] at hm
            linarith [hm.2, hmul_ge]
          have hmProf_le : Real.sqrt (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)) ≤ mProfI.hi.toReal := by
            have hmP0 : 0 ≤ mProfArg.toReal := by
              dsimp [mProfArg]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
            have harg_m := nonnegInterval_mem (le_max_left 0 _) (max_le hmP0 hmProf_arg_ge)
            have hsq_eq : Real.sqrt (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)) =
                Real.sqrt (max 0 (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|))) := by
              rcases le_total 0 (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)) with h0 | h0
              · rw [max_eq_right h0]
              · rw [max_eq_left h0, Real.sqrt_eq_zero_of_nonpos h0, Real.sqrt_zero]
            rw [hsq_eq]
            exact (DInterval.mem_sqrtChecked hmProf harg_m).2
          obtain ⟨_, hc_u⟩ := DInterval.mem_sinCosChecked hscU huI_m
          have hre1_m : re1I.mem (Real.cos u + (r - 1) * u ^ 3 / 6) := by
            have hm := DInterval.mem_add hc_u (DInterval.mem_mul hrm1_6_m (DInterval.mem_pow huI_m 3))
            rwa [show (r - 1) / 6 * u ^ 3 = (r - 1) * u ^ 3 / 6 by ring] at hm
          have hreSq_ge : max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) ≤ reSqHi.toReal := by
            dsimp [reSqHi]; rw [SInt.toReal_max]
            exact max_le_max (DInterval.mem_sq hc_u).2 (DInterval.mem_sq hre1_m).2
          have hanch_arg_ge : max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) +
              (u ^ 6 / 36) * compensatedSkewCapG r Z ≤ anchArg.toReal := by
            dsimp [anchArg]; rw [SInt.toReal_maxZero]
            refine le_trans ?_ (le_max_right 0 _)
            have hu6_m := DInterval.mem_divNat (DInterval.mem_pow huI_m 6) (by decide : 1 ≤ 36)
            rw [Nat.cast_ofNat] at hu6_m
            have hmul_g : (u ^ 6 / 36) * compensatedSkewCapG r Z ≤ (u ^ 6 / 36) * gHi.toReal :=
              mul_le_mul_of_nonneg_left hgHi (by positivity)
            have hm := DInterval.mem_add
              (nonnegInterval_mem (le_max_of_le_left (sq_nonneg _)) hreSq_ge)
              (DInterval.mem_mul hu6_m (ptH_mem gHi))
            linarith [hm.2, hmul_g]
          have hmAnch_le : Real.sqrt (max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) +
              (u ^ 6 / 36) * compensatedSkewCapG r Z) ≤ mAnchI.hi.toReal := by
            have h0_anch : 0 ≤ max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) +
                (u ^ 6 / 36) * compensatedSkewCapG r Z :=
              add_nonneg (le_max_of_le_left (sq_nonneg _))
                (mul_nonneg (by positivity) (hP.compensatedSkewCapG_nonneg_of_bounds hr hZ0 hZ))
            exact (DInterval.mem_sqrtChecked hmAnch (nonnegInterval_mem h0_anch hanch_arg_ge)).2
          have hmu_le : ‖marginalCharFun P u‖ ≤ muHi.toReal := by
            refine hm_act.trans ?_
            unfold actualModulusCap; dsimp [muHi]
            rw [SInt.toReal_min, SInt.toReal_min]
            have hone_ge : (1 : ℝ) ≤ one.hi.toReal := by
              have hm : one.mem (1 : ℝ) := by simpa [one] using DInterval.mem_ofNat 1
              exact hm.2
            exact min_le_min hone_ge (min_le_min hmProf_le hmAnch_le)
          have hmu_nn : 0 ≤ muHi.toReal := (norm_nonneg _).trans hmu_le
          -- 2. Real-part gap `|(marginalCharFun P u).re - exp(-u^2/2)| ≤ AuHi.toReal`:
          have hre_gap : |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ AuHi.toReal := by
            refine (hP.abs_re_marginalCharFun_sub_exp_le_compensatedRealGapA hu_0pi hr).trans ?_
            unfold compensatedRealGapA; dsimp [AuHi]; rw [SInt.toReal_max]
            exact max_le_max (hA0_le u hu_icc) (hA1_le u hu_icc)
          -- 3. Imaginary-part gap `|(marginalCharFun P u).im - ...| ≤ BuHi.toReal`:
          have hγG : thirdSignedMoment P ^ 2 ≤ gHi.toReal :=
            (hP.thirdSignedMoment_sq_le_compensatedSkewCapG hr hZ0 hZ).trans hgHi
          have heu_m : eUI.mem (Real.exp (-u ^ 2 / 2)) := by
            have hsq2 := DInterval.mem_divNat (DInterval.mem_sq huI_m) (by decide : 1 ≤ 2)
            rw [Nat.cast_ofNat] at hsq2
            have hm := mem_expNegPow2Checked heUI hsq2
            rwa [show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring] at hm
          have hbu_val : Real.sqrt gHi.toReal * u ^ 3 / 6 ≤ buHi.toReal := by
            dsimp [buHi]; rw [SInt.toReal_maxZero]
            refine le_trans ?_ (le_max_right 0 _)
            have hm := DInterval.mem_divNat
              (DInterval.mem_mul (ptH_mem sqGHi) (DInterval.mem_pow huI_m 3)) (by decide : 1 ≤ 6)
            rw [Nat.cast_ofNat] at hm
            have hle1 : Real.sqrt gHi.toReal * u ^ 3 ≤ sqGHi.toReal * u ^ 3 :=
              mul_le_mul_of_nonneg_right hsqG (pow_nonneg hu_pos.le 3)
            linarith [hm.2, div_le_div_of_nonneg_right hle1 (by norm_num : (0 : ℝ) ≤ 6)]
          have him_gap : |(marginalCharFun P u).im -
              (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6)| ≤ BuHi.toReal := by
            have hact := hP.abs_im_marginalCharFun_sub_edgeworth_le_compensatedImagGapB
              (hP.integrable_abs_pow_five_of_ae_abs_le hsupp)
              ((hP.fourthMoment_le_compensatedRadialM4 hsupp hr).trans hm4)
              ((hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hr).trans hm5)
              hg0 hγG hu_pos.le
            refine hact.trans ?_
            unfold compensatedImagGapB
            have hb4_m := DInterval.mem_divNat
              (DInterval.mem_mul (ptH_mem m4Hi) (DInterval.mem_pow huI_m 4)) (by decide : 1 ≤ 24)
            have hb5_m := DInterval.mem_divNat
              (DInterval.mem_mul (ptH_mem m5Hi) (DInterval.mem_pow huI_m 5)) (by decide : 1 ≤ 120)
            rw [Nat.cast_ofNat] at hb4_m hb5_m
            have hmin45_le : min (m4Hi.toReal * u ^ 4 / 24) (m5Hi.toReal * u ^ 5 / 120) ≤
                minM45Hi.toReal := by
              dsimp [minM45Hi]; rw [SInt.toReal_maxZero, SInt.toReal_min]
              exact (min_le_min hb4_m.2 hb5_m.2).trans (le_max_right 0 _)
            have h1sub_nn : 0 ≤ 1 - Real.exp (-u ^ 2 / 2) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
            have h1sub_le : 1 - Real.exp (-u ^ 2 / 2) ≤ oneSubEHi.toReal := by
              dsimp [oneSubEHi]; rw [SInt.toReal_maxZero]
              have hm := DInterval.mem_sub (DInterval.mem_ofNat 1) heu_m
              rw [Nat.cast_one] at hm
              exact hm.2.trans (le_max_right 0 _)
            have hbu_nn : 0 ≤ Real.sqrt gHi.toReal * u ^ 3 / 6 := by positivity
            have hsec_m := DInterval.mem_mul
              (nonnegInterval_mem hbu_nn hbu_val)
              (nonnegInterval_mem h1sub_nn h1sub_le)
            have htot_m := DInterval.mem_add
              (nonnegInterval_mem (le_min (by positivity) (by positivity)) hmin45_le)
              hsec_m
            exact htot_m.2
          -- 4. Power telescoping bound `≤ capHi.toReal`:
          have htel := norm_marginalCharFun_pow_sub_edgeworthCharFun_le P hn hu_pos.le
            hg0 hγG hmu_le hre_gap him_gap
          dsimp only at htel
          have hcap_eq : capHi.toReal = max (0 : ℝ) (min
              (DInterval.add
                (DInterval.mul (ptH abNormI.hi) (ptH (sumPowPairHiDI n 0 n (ptH muHi)
                  (ptH (DInterval.mul (ptH gExpHi) (ptH rad1bI.hi)).hi) SInt.zero)))
                (DInterval.mulNat ((n * (n - 1)) / 2)
                  (DInterval.mul (DInterval.sq (ptH buHi))
                    (DInterval.mul (ptH (DInterval.pow (ptH gExpHi) n).hi)
                      (DInterval.pow (ptH rad1bI.hi) (n - 2)))))).hi.toReal
              (DInterval.add (DInterval.pow (ptH muHi) n)
                (DInterval.mul (ptH (DInterval.pow (ptH gExpHi) n).hi) (ptH radNbI.hi))).hi.toReal) := by
            dsimp [capHi]
            rw [SInt.toReal_maxZero, SInt.toReal_min]
          rw [hcap_eq]
          refine (htel.trans ?_).trans (le_max_right (0 : ℝ) _)
          refine min_le_min ?_ ?_
          · -- Branch 1 of `compensatedTelescopeBound`:
            set g_u := Real.exp (-u ^ 2 / 2)
            set b_u := Real.sqrt gHi.toReal * u ^ 3 / 6
            set W_u := g_u * Real.sqrt (1 + b_u ^ 2)
            have hg_nn : 0 ≤ g_u := (Real.exp_pos _).le
            have hg_le : g_u ≤ gExpHi.toReal := by
              dsimp [gExpHi]; rw [SInt.toReal_maxZero]
              exact heu_m.2.trans (le_max_right 0 _)
            have hbu_nn : 0 ≤ b_u := by dsimp [b_u]; positivity
            have hbu2_le : b_u ^ 2 ≤ buHi.toReal ^ 2 := pow_le_pow_left₀ hbu_nn hbu_val 2
            have hrad1b_m := DInterval.mem_sqrtChecked hrad1b
              (DInterval.mem_add (DInterval.mem_ofNat 1) (DInterval.mem_sq (ptH_mem buHi)))
            rw [Nat.cast_one] at hrad1b_m
            have hrad1b_ge : Real.sqrt (1 + b_u ^ 2) ≤ rad1bI.hi.toReal :=
              (Real.sqrt_le_sqrt (by linarith [hbu2_le])).trans hrad1b_m.2
            set WHi := (DInterval.mul (ptH gExpHi) (ptH rad1bI.hi)).hi
            have hW_nn : 0 ≤ W_u := by dsimp [W_u]; positivity
            have hW_le : W_u ≤ WHi.toReal :=
              (mul_le_mul hg_le hrad1b_ge (Real.sqrt_nonneg _) (hg_nn.trans hg_le)).trans
                (DInterval.mem_mul (ptH_mem gExpHi) (ptH_mem rad1bI.hi)).2
            have hab_m := DInterval.mem_sqrtChecked habNorm
              (DInterval.mem_add (DInterval.mem_sq (ptH_mem AuHi)) (DInterval.mem_sq (ptH_mem BuHi)))
            have hsPow_ge : (∑ j ∈ Finset.range n, muHi.toReal ^ j * W_u ^ (n - 1 - j)) ≤
                (sumPowPairHiDI n 0 n (ptH muHi) (ptH WHi) SInt.zero).toReal := by
              have h1 : (∑ j ∈ Finset.range n, muHi.toReal ^ j * W_u ^ (n - 1 - j)) ≤
                  ∑ j ∈ Finset.range n, muHi.toReal ^ (0 + j) * WHi.toReal ^ (n - 1 - (0 + j)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                simp only [Nat.zero_add]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_nn hW_le _) (pow_nonneg hmu_nn j)
              have h2 := sumPowPairHiDI_sound n 0 n SInt.zero hmu_nn (hW_nn.trans hW_le)
                (ptH_mem muHi) (ptH_mem WHi)
              rw [SInt.toReal_zero, zero_add] at h2
              exact h1.trans h2
            set sPowHi := sumPowPairHiDI n 0 n (ptH muHi) (ptH WHi) SInt.zero
            have hp1_raw : Real.sqrt (AuHi.toReal ^ 2 + BuHi.toReal ^ 2) *
                (∑ j ∈ Finset.range n, muHi.toReal ^ j * W_u ^ (n - 1 - j)) ≤
                abNormI.hi.toReal * sPowHi.toReal := by
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, muHi.toReal ^ j * W_u ^ (n - 1 - j) :=
                Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hmu_nn j) (pow_nonneg hW_nn _)
              exact mul_le_mul hab_m.2 hsPow_ge hsum_nn ((Real.sqrt_nonneg _).trans hab_m.2)
            have hI1_m := DInterval.mem_mul (ptH_mem abNormI.hi) (ptH_mem sPowHi)
            have hch2_eq : (Nat.choose n 2 : ℝ) = (((n * (n - 1)) / 2 : Nat) : ℝ) := by
              rw [Nat.choose_two_right]
            have hrpow_eq : (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) =
                (Real.sqrt (1 + b_u ^ 2)) ^ (n - 2) := by
              rw [Real.sqrt_eq_rpow,
                ← Real.rpow_natCast ((1 + b_u ^ 2) ^ (1 / 2 : ℝ)) (n - 2),
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
            have hgn_le : g_u ^ n ≤ (DInterval.pow (ptH gExpHi) n).hi.toReal :=
              (pow_le_pow_left₀ hg_nn hg_le n).trans (DInterval.mem_pow (ptH_mem gExpHi) n).2
            have hI2_m := DInterval.mem_mulNat ((n * (n - 1)) / 2)
              (DInterval.mem_mul (DInterval.mem_sq (ptH_mem buHi))
                (DInterval.mem_mul (ptH_mem (DInterval.pow (ptH gExpHi) n).hi)
                  (DInterval.mem_pow (ptH_mem rad1bI.hi) (n - 2))))
            have hp2_raw : (Nat.choose n 2 : ℝ) * b_u ^ 2 * g_u ^ n *
                (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤
                (((n * (n - 1)) / 2 : Nat) : ℝ) *
                  (buHi.toReal ^ 2 * ((DInterval.pow (ptH gExpHi) n).hi.toReal * rad1bI.hi.toReal ^ (n - 2))) := by
              rw [hch2_eq, hrpow_eq]
              have hprod : b_u ^ 2 * (g_u ^ n * (Real.sqrt (1 + b_u ^ 2)) ^ (n - 2)) ≤
                  buHi.toReal ^ 2 * ((DInterval.pow (ptH gExpHi) n).hi.toReal * rad1bI.hi.toReal ^ (n - 2)) :=
                mul_le_mul hbu2_le
                  (mul_le_mul hgn_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad1b_ge (n - 2))
                    (pow_nonneg (Real.sqrt_nonneg _) _) ((pow_nonneg hg_nn n).trans hgn_le))
                  (by positivity) (sq_nonneg _)
              have hmul_c := mul_le_mul_of_nonneg_left hprod
                (Nat.cast_nonneg ((n * (n - 1)) / 2))
              linarith [hmul_c,
                show (((n * (n - 1)) / 2 : Nat) : ℝ) *
                  (b_u ^ 2 * (g_u ^ n * Real.sqrt (1 + b_u ^ 2) ^ (n - 2))) =
                  (((n * (n - 1)) / 2 : Nat) : ℝ) * b_u ^ 2 * g_u ^ n *
                    Real.sqrt (1 + b_u ^ 2) ^ (n - 2) by ring]
            exact (add_le_add hp1_raw hp2_raw).trans (DInterval.mem_add hI1_m hI2_m).2
          · -- Branch 2 of `compensatedTelescopeBound`:
            set g_u := Real.exp (-u ^ 2 / 2)
            set b_u := Real.sqrt gHi.toReal * u ^ 3 / 6
            have hg_nn : 0 ≤ g_u := (Real.exp_pos _).le
            have hg_le : g_u ≤ gExpHi.toReal := by
              dsimp [gExpHi]; rw [SInt.toReal_maxZero]
              exact heu_m.2.trans (le_max_right 0 _)
            have hgn_le : g_u ^ n ≤ (DInterval.pow (ptH gExpHi) n).hi.toReal :=
              (pow_le_pow_left₀ hg_nn hg_le n).trans (DInterval.mem_pow (ptH_mem gExpHi) n).2
            have hradNb_m := DInterval.mem_sqrtChecked hradNb
              (DInterval.mem_add (DInterval.mem_ofNat 1)
                (DInterval.mem_sq (DInterval.mem_mulNat n (ptH_mem buHi))))
            rw [Nat.cast_one] at hradNb_m
            have hnbu_le : (n : ℝ) ^ 2 * b_u ^ 2 ≤ ((n : ℝ) * buHi.toReal) ^ 2 := by
              have h1 : (n : ℝ) ^ 2 * b_u ^ 2 = ((n : ℝ) * b_u) ^ 2 := by ring
              rw [h1]
              exact pow_le_pow_left₀ (by dsimp [b_u]; positivity)
                (mul_le_mul_of_nonneg_left hbu_val (Nat.cast_nonneg n)) 2
            have hradNb_ge : Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2) ≤ radNbI.hi.toReal :=
              (Real.sqrt_le_sqrt (by linarith [hnbu_le])).trans hradNb_m.2
            have hJ1_m := DInterval.mem_pow (ptH_mem muHi) n
            have hJ2_m := DInterval.mem_mul
              (ptH_mem (DInterval.pow (ptH gExpHi) n).hi) (ptH_mem radNbI.hi)
            have h2_raw : g_u ^ n * Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2) ≤
                (DInterval.pow (ptH gExpHi) n).hi.toReal * radNbI.hi.toReal :=
              mul_le_mul hgn_le hradNb_ge (Real.sqrt_nonneg _) ((pow_nonneg hg_nn n).trans hgn_le)
            exact (add_le_add le_rfl h2_raw).trans (DInterval.mem_add hJ1_m hJ2_m).2
        -- Integrate over `(a, b]`:
        have hcell := integral_Ioc_compensatedCharDiff_div_cube_le P (by omega : 0 < n) ha_pos hab hcap_pt
        set wtHi := SInt.maxZero
          (DInterval.divNat (DInterval.sub (DInterval.invPos sqAI) (DInterval.invPos sqBI)) 2).hi
        have hwt_le : (a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2 ≤ wtHi.toReal := by
          dsimp [wtHi]; rw [SInt.toReal_maxZero]
          refine le_trans ?_ (le_max_right 0 _)
          have hza : a ^ (-2 : ℤ) = 1 / a ^ 2 := by rw [zpow_neg, zpow_ofNat, one_div]
          have hzb : b ^ (-2 : ℤ) = 1 / b ^ 2 := by rw [zpow_neg, zpow_ofNat, one_div]
          rw [hza, hzb]
          have hm := DInterval.mem_divNat
            (DInterval.mem_sub (DInterval.mem_invPos hsqA_pg (DInterval.mem_sq haI_m))
              (DInterval.mem_invPos hsqB_pg (DInterval.mem_sq hbI_m)))
            (by decide : 1 ≤ 2)
          rw [Nat.cast_ofNat] at hm
          exact hm.2
        have hcap_nn : 0 ≤ capHi.toReal := by
          dsimp [capHi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
        have hprod := (mul_le_mul_of_nonneg_left hwt_le hcap_nn).trans
          (DInterval.mem_mul (ptH_mem capHi) (ptH_mem wtHi)).2
        simpa [compensatedCharDiff, a, b] using hcell.trans hprod
      · rw [Bool.eq_false_iff.mpr hg_pi] at hok; cases hok
    · rw [Bool.eq_false_iff.mpr hg_pg] at hok; cases hok
  · rw [Bool.eq_false_iff.mpr hg_ab] at hok; cases hok

attribute [local irreducible] evalHighCellDI

private theorem evalHighSegTreeDI_sound :
    ∀ (depth aN bN den : Nat) {n : Nat} {rI a0I : DInterval}
      {dHi gHi sqGHi m4Hi m5Hi out : SInt}
      {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P)
      {R r D Z : ℝ} (_hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
      (_hn : 2 ≤ n) (_hr : thirdAbsoluteMoment P ≤ r)
      (_hr1 : 1 ≤ r) (_hrI : rI.mem r) (_ha0I : a0I.mem fourierProfileA0)
      (_hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
      (_hdHi : D ≤ dHi.toReal) (_hdHi0 : 0 ≤ dHi.toReal)
      (_hZ0 : 0 ≤ Z) (_hZ : Z ≤ surrogateZeta P)
      (_hgHi : compensatedSkewCapG r Z ≤ gHi.toReal) (_hg0 : 0 ≤ gHi.toReal)
      (_hsqG : Real.sqrt gHi.toReal ≤ sqGHi.toReal)
      (_hm4 : compensatedRadialM4 R r ≤ m4Hi.toReal) (_hm4_0 : 0 ≤ m4Hi.toReal)
      (_hm5 : compensatedRadialM5 R r ≤ m5Hi.toReal) (_hm5_0 : 0 ≤ m5Hi.toReal)
      (_haN : 0 < aN) (_hab : aN ≤ bN) (_hden : 0 < den)
      (_hok : evalHighSegTreeDI depth aN bN den n rI a0I dHi gHi sqGHi m4Hi m5Hi = some out),
      (∫ u in Ioc ((aN : ℝ) / (den : ℝ)) ((bN : ℝ) / (den : ℝ)),
        ‖compensatedCharDiff P n u‖ / u ^ 3) ≤ out.toReal
  | 0, aN, bN, den, _, _, _, _, _, _, _, _, _, _, hP, _, _, _, _, hsupp, hn, hr, hr1, hrI, ha0I,
      hD, hdHi, hdHi0, hZ0, hZ, hgHi, hg0, hsqG, hm4, hm4_0, hm5, hm5_0, _, _, _, hok =>
      evalHighCellDI_sound hP hsupp hn hr hr1 hrI ha0I hD hdHi hdHi0 hZ0 hZ hgHi hg0 hsqG
        hm4 hm4_0 hm5 hm5_0 hok
  | d + 1, aN, bN, den, n, rI, a0I, dHi, gHi, sqGHi, m4Hi, m5Hi, out, P, hP, R, r, D, Z,
      hsupp, hn, hr, hr1, hrI, ha0I, hD, hdHi, hdHi0, hZ0, hZ, hgHi, hg0, hsqG, hm4, hm4_0,
      hm5, hm5_0, haN, hab, hden, hok => by
      unfold evalHighSegTreeDI at hok
      cases hl : evalHighSegTreeDI d (2 * aN) (aN + bN) (2 * den)
          n rI a0I dHi gHi sqGHi m4Hi m5Hi with
      | none => rw [hl] at hok; cases hok
      | some lHi =>
      rw [hl] at hok
      cases hr_t : evalHighSegTreeDI d (aN + bN) (2 * bN) (2 * den)
          n rI a0I dHi gHi sqGHi m4Hi m5Hi with
      | none => rw [hr_t] at hok; cases hok
      | some rHi =>
      rw [hr_t] at hok
      simp (config := { proj := false }) only [SInt.letForce] at hok
      injection hok with hok; subst hok
      have hL := evalHighSegTreeDI_sound d (2 * aN) (aN + bN) (2 * den) hP hsupp hn hr hr1 hrI ha0I
        hD hdHi hdHi0 hZ0 hZ hgHi hg0 hsqG hm4 hm4_0 hm5 hm5_0 (by omega) (by omega) (by omega) hl
      have hR := evalHighSegTreeDI_sound d (aN + bN) (2 * bN) (2 * den) hP hsupp hn hr hr1 hrI ha0I
        hD hdHi hdHi0 hZ0 hZ hgHi hg0 hsqG hm4 hm4_0 hm5 hm5_0 (by omega) (by omega) (by omega) hr_t
      have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have ha_eq : ((2 * aN : Nat) : ℝ) / ((2 * den : Nat) : ℝ) = (aN : ℝ) / (den : ℝ) := by
        push_cast; field_simp [hden_r.ne']
      have hb_eq : ((2 * bN : Nat) : ℝ) / ((2 * den : Nat) : ℝ) = (bN : ℝ) / (den : ℝ) := by
        push_cast; field_simp [hden_r.ne']
      set a : ℝ := (aN : ℝ) / (den : ℝ)
      set m : ℝ := ((aN + bN : Nat) : ℝ) / ((2 * den : Nat) : ℝ)
      set b : ℝ := (bN : ℝ) / (den : ℝ)
      rw [ha_eq] at hL; rw [hb_eq] at hR
      have ha_pos : 0 < a := div_pos (by exact_mod_cast haN) hden_r
      have ham : a ≤ m := by
        rw [← ha_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 * aN ≤ aN + bN)) (by positivity)
      have hmb : m ≤ b := by
        rw [← hb_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : aN + bN ≤ 2 * bN)) (by positivity)
      have hint_a := integrableOn_norm_compensatedCharDiff_div_cube P (by omega : 0 < n) ha_pos
      have hint_l : IntegrableOn (fun u : ℝ => ‖compensatedCharDiff P n u‖ / u ^ 3) (Ioc a m) :=
        hint_a.mono_set (fun _ hu => hu.1)
      have hint_r : IntegrableOn (fun u : ℝ => ‖compensatedCharDiff P n u‖ / u ^ 3) (Ioc m b) :=
        hint_a.mono_set (fun _ hu => ham.trans_lt hu.1)
      have hdisj : Disjoint (Ioc a m) (Ioc m b) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
      rw [← Set.Ioc_union_Ioc_eq_Ioc ham hmb, setIntegral_union hdisj measurableSet_Ioc hint_l hint_r,
        SInt.toReal_add]
      exact add_le_add hL hR

attribute [local irreducible] evalHighSegTreeDI

private theorem computeHighBandParamsDI_sound
    {R r : URat} {bp : HighBandParamsDI}
    (hbp : computeHighBandParamsDI R r = some bp) :
    1 ≤ r.toReal ∧ R.toReal ≤ 3 ∧
      bp.rI.mem r.toReal ∧
      bp.a0I.mem fourierProfileA0 ∧
      0 ≤ bp.zLo.toReal ∧ bp.zLo.toReal ≤ surrogateB r.toReal ∧
      r.toReal + surrogateB r.toReal ≤ bp.dHi.toReal ∧ 0 ≤ bp.dHi.toReal ∧
      compensatedSkewCapG r.toReal bp.zLo.toReal ≤ bp.gHi.toReal ∧ 0 ≤ bp.gHi.toReal ∧
      Real.sqrt bp.gHi.toReal ≤ bp.sqGHi.toReal ∧
      compensatedRadialM4 R.toReal r.toReal ≤ bp.m4Hi.toReal ∧ 0 ≤ bp.m4Hi.toReal ∧
      compensatedRadialM5 R.toReal r.toReal ≤ bp.m5Hi.toReal ∧ 0 ≤ bp.m5Hi.toReal := by
  unfold computeHighBandParamsDI at hbp
  obtain ⟨hg0, hbp⟩ := guard_cond_eq_some hbp
  simp only [Bool.and_eq_true] at hg0
  rcases hg0 with ⟨⟨⟨hR_pos, hr_pos⟩, hr1_b⟩, hR3_b⟩
  have hR_v := URat.valid_of_pos hR_pos
  have hr_v := URat.valid_of_pos hr_pos
  have hr1 : 1 ≤ r.toReal := by
    have := URat.toReal_le_of_leVal (by decide) hr_v hr1_b
    simpa [URat.toReal] using this
  have hR3 : R.toReal ≤ 3 := by
    have := URat.toReal_le_of_leVal hR_v (by decide) hR3_b
    simpa [URat.toReal] using this
  obtain ⟨hdenR_pg, hbp⟩ := guard_cond_eq_some hbp
  obtain ⟨a0I, ha0, hbp⟩ := Option.bind_eq_some_iff.mp hbp
  obtain ⟨sqR8, hsqR8, hbp⟩ := Option.bind_eq_some_iff.mp hbp
  obtain ⟨hb_nn, hbp⟩ := guard_cond_eq_some hbp
  obtain ⟨sqGI, hsqG, hbp⟩ := Option.bind_eq_some_iff.mp hbp
  injection hbp with hbp; subst hbp
  dsimp only
  have hrI_m := DInterval.mem_ofURat hr_v
  have hRI_m := DInterval.mem_ofURat hR_v
  have ha0_m := (DInterval.mem_profileA0Checked ha0).1
  have hsqR8_m := DInterval.mem_sqrtChecked hsqR8
    (DInterval.mem_add (DInterval.mem_sq hrI_m) (DInterval.mem_ofNat 8))
  rw [Nat.cast_ofNat] at hsqR8_m
  set bI := DInterval.divNat (DInterval.sub sqR8 (DInterval.ofURat r)) 2
  have hbI_m : bI.mem (surrogateB r.toReal) := by
    unfold surrogateB
    have hm := DInterval.mem_divNat (DInterval.mem_sub hsqR8_m hrI_m) (by decide : 1 ≤ 2)
    rw [Nat.cast_ofNat] at hm; exact hm
  have hzLo_nn : 0 ≤ bI.lo.toReal := (DInterval.nonnegGuard_iff bI).mp hb_nn
  set dHi := SInt.maxZero (DInterval.add (DInterval.ofURat r) (ptH bI.hi)).hi
  have hdHi0 : 0 ≤ dHi.toReal := by
    dsimp [dHi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hdHi_ge : r.toReal + surrogateB r.toReal ≤ dHi.toReal := by
    dsimp [dHi]; rw [SInt.toReal_maxZero]
    exact ((add_le_add le_rfl hbI_m.2).trans
      (DInterval.mem_add hrI_m (ptH_mem bI.hi)).2).trans (le_max_right 0 _)
  set gHi := SInt.maxZero (SInt.min
    (DInterval.mul (DInterval.sub (DInterval.ofURat r) (DInterval.ofNat 1))
      (DInterval.add (DInterval.ofURat r) (DInterval.ofURat ⟨5, 3⟩))).hi
    (DInterval.sub (DInterval.sq (DInterval.ofURat r)) (DInterval.sq (ptH bI.lo))).hi)
  have hgHi_nn : 0 ≤ gHi.toReal := by
    dsimp [gHi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hgHi_ge : compensatedSkewCapG r.toReal bI.lo.toReal ≤ gHi.toReal := by
    unfold compensatedSkewCapG; dsimp [gHi]; rw [SInt.toReal_maxZero, SInt.toReal_min]
    refine (min_le_min ?_ ?_).trans (le_max_right 0 _)
    · have h53 : (DInterval.ofURat ⟨5, 3⟩).mem (5 / 3 : ℝ) := by
        have heq : (⟨5, 3⟩ : URat).toReal = 5 / 3 := by norm_num [URat.toReal]
        exact heq ▸ DInterval.mem_ofURat (q := ⟨5, 3⟩) (by decide)
      have hm := DInterval.mem_mul (DInterval.mem_sub hrI_m (DInterval.mem_ofNat 1))
        (DInterval.mem_add hrI_m h53)
      rw [Nat.cast_one] at hm; exact hm.2
    · exact (DInterval.mem_sub (DInterval.mem_sq hrI_m) (DInterval.mem_sq (ptH_mem bI.lo))).2
  have hsqG_m := DInterval.mem_sqrtChecked hsqG (ptH_mem gHi)
  have h12_m : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    have heq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by norm_num [URat.toReal]
    exact heq ▸ DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  set denR := DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)
  have hdenR_m : denR.mem (R.toReal + 1 / 2) := DInterval.mem_add hRI_m h12_m
  set m4Hi := SInt.maxZero (SInt.min
    (DInterval.mul (DInterval.ofURat R) (DInterval.ofURat r)).hi
    (DInterval.add (DInterval.ofNat 1)
      (DInterval.mul (DInterval.divPos (DInterval.sq (DInterval.add (DInterval.ofURat R) (DInterval.ofNat 1))) denR)
        (DInterval.sub (DInterval.ofURat r) (DInterval.ofNat 1)))).hi)
  have hm4_nn : 0 ≤ m4Hi.toReal := by
    dsimp [m4Hi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hm4_ge : compensatedRadialM4 R.toReal r.toReal ≤ m4Hi.toReal := by
    unfold compensatedRadialM4; dsimp [m4Hi]; rw [SInt.toReal_maxZero, SInt.toReal_min]
    refine (min_le_min (DInterval.mem_mul hRI_m hrI_m).2 ?_).trans (le_max_right 0 _)
    have hk4_m := DInterval.mem_divPos hdenR_pg
      (DInterval.mem_sq (DInterval.mem_add hRI_m (DInterval.mem_ofNat 1))) hdenR_m
    have hm := DInterval.mem_add (DInterval.mem_ofNat 1)
      (DInterval.mem_mul hk4_m (DInterval.mem_sub hrI_m (DInterval.mem_ofNat 1)))
    rw [Nat.cast_one] at hm; exact hm.2
  set m5Hi := SInt.maxZero (SInt.min
    (DInterval.mul (DInterval.ofURat R) (ptH m4Hi)).hi
    (DInterval.add (DInterval.ofNat 1)
      (DInterval.mul (DInterval.divPos
        (DInterval.add
          (DInterval.add (DInterval.pow (DInterval.ofURat R) 3) (DInterval.mulNat 2 (DInterval.sq (DInterval.ofURat R))))
          (DInterval.add (DInterval.mulNat 3 (DInterval.ofURat R)) (DInterval.ofURat ⟨3, 2⟩))) denR)
        (DInterval.sub (DInterval.ofURat r) (DInterval.ofNat 1)))).hi)
  have hm5_nn : 0 ≤ m5Hi.toReal := by
    dsimp [m5Hi]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hm5_ge : compensatedRadialM5 R.toReal r.toReal ≤ m5Hi.toReal := by
    unfold compensatedRadialM5; dsimp [m5Hi]; rw [SInt.toReal_maxZero, SInt.toReal_min]
    refine (min_le_min ?_ ?_).trans (le_max_right 0 _)
    · have hR0 : 0 ≤ R.toReal := (URat.toReal_pos_of_pos hR_pos).le
      exact (mul_le_mul_of_nonneg_left hm4_ge hR0).trans
        (DInterval.mem_mul hRI_m (ptH_mem m4Hi)).2
    · have h32_m : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
        have heq : (⟨3, 2⟩ : URat).toReal = 3 / 2 := by norm_num [URat.toReal]
        exact heq ▸ DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
      have hnum5_m := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_pow hRI_m 3) (DInterval.mem_mulNat 2 (DInterval.mem_sq hRI_m)))
        (DInterval.mem_add (DInterval.mem_mulNat 3 hRI_m) h32_m)
      rw [Nat.cast_ofNat, Nat.cast_ofNat] at hnum5_m
      have heq5 : R.toReal ^ 3 + 2 * R.toReal ^ 2 + (3 * R.toReal + 3 / 2) =
          R.toReal ^ 3 + 2 * R.toReal ^ 2 + 3 * R.toReal + 3 / 2 := by ring
      rw [heq5] at hnum5_m
      have hk5_m := DInterval.mem_divPos hdenR_pg hnum5_m hdenR_m
      have hm := DInterval.mem_add (DInterval.mem_ofNat 1)
        (DInterval.mem_mul hk5_m (DInterval.mem_sub hrI_m (DInterval.mem_ofNat 1)))
      rw [Nat.cast_one] at hm
      exact hm.2
  exact ⟨hr1, hR3, hrI_m, ha0_m, hzLo_nn, hbI_m.1, hdHi_ge, hdHi0,
    hgHi_ge, hgHi_nn, hsqG_m.2, hm4_ge, hm4_nn, hm5_ge, hm5_nn⟩

attribute [local irreducible] computeHighBandParamsDI

private theorem evalHighTailDI_sound
    {n : Nat} {sqGHi tailHi : SInt} {G : ℝ}
    (hn : 2 ≤ n) (hsqG : Real.sqrt G ≤ sqGHi.toReal)
    (htail : evalHighTailDI n sqGHi = some tailHi) :
    compensatedTailBound n (25 / 8 : ℝ) G ≤ tailHi.toReal := by
  unfold evalHighTailDI at htail
  obtain ⟨hnTI_pg, htail⟩ := guard_cond_eq_some htail
  obtain ⟨eT, heT, htail⟩ := Option.bind_eq_some_iff.mp htail
  injection htail with htail; subst htail
  unfold compensatedTailBound
  rw [SInt.toReal_add]
  have htI_m : (DInterval.ofURat ⟨25, 8⟩).mem (25 / 8 : ℝ) := by
    have heq : (⟨25, 8⟩ : URat).toReal = 25 / 8 := by norm_num [URat.toReal]
    exact heq ▸ DInterval.mem_ofURat (q := ⟨25, 8⟩) (by decide)
  have hinvTI_m : (DInterval.ofURat ⟨8, 25⟩).mem (8 / 25 : ℝ) := by
    have heq : (⟨8, 25⟩ : URat).toReal = 8 / 25 := by norm_num [URat.toReal]
    exact heq ▸ DInterval.mem_ofURat (q := ⟨8, 25⟩) (by decide)
  have h1_m := DInterval.mem_divNat (DInterval.mem_sq hinvTI_m) (by decide : 1 ≤ 2)
  rw [Nat.cast_ofNat] at h1_m
  have hz2 : 1 / (2 * (25 / 8 : ℝ) ^ 2) = (8 / 25 : ℝ) ^ 2 / 2 := by norm_num
  have hz3 : (25 / 8 : ℝ) ^ (-3 : ℤ) = (8 / 25 : ℝ) ^ 3 := by norm_num
  rw [hz2, hz3]
  have heT_m : eT.mem (Real.exp (-((25 / 8 : ℝ) ^ 2 / 2))) := by
    have hsq2 := DInterval.mem_divNat (DInterval.mem_sq htI_m) (by decide : 1 ≤ 2)
    rw [Nat.cast_ofNat] at hsq2
    exact mem_expNegPow2Checked heT hsq2
  have heNT_m := DInterval.mem_pow heT_m n
  have heNT_eq : (Real.exp (-((25 / 8 : ℝ) ^ 2 / 2))) ^ n =
      Real.exp (-(n : ℝ) * (25 / 8 : ℝ) ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heNT_eq] at heNT_m
  have h2a_m := DInterval.mem_divPos hnTI_pg
    (nonnegInterval_mem (Real.exp_pos _).le heNT_m.2)
    (DInterval.mem_mulNat n htI_m)
  have hnG_m := DInterval.mem_divNat (DInterval.mem_mulNat n (ptH_mem sqGHi)) (by decide : 1 ≤ 6)
  rw [Nat.cast_ofNat] at hnG_m
  have h2b_m := DInterval.mem_add (DInterval.mem_pow hinvTI_m 3) hnG_m
  have hmul_di := DInterval.mem_mul h2a_m h2b_m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2a_nn : 0 ≤ Real.exp (-(n : ℝ) * (25 / 8 : ℝ) ^ 2 / 2) / ((n : ℝ) * (25 / 8 : ℝ)) :=
    div_nonneg (Real.exp_pos _).le (by positivity)
  have hmul_real : (Real.exp (-(n : ℝ) * (25 / 8 : ℝ) ^ 2 / 2) / ((n : ℝ) * (25 / 8 : ℝ))) *
      ((8 / 25 : ℝ) ^ 3 + (n : ℝ) * Real.sqrt G / 6) ≤
      (Real.exp (-(n : ℝ) * (25 / 8 : ℝ) ^ 2 / 2) / ((n : ℝ) * (25 / 8 : ℝ))) *
      ((8 / 25 : ℝ) ^ 3 + (n : ℝ) * sqGHi.toReal / 6) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqG hn_pos.le) (by norm_num)))
      h2a_nn
  exact add_le_add h1_m.2 (hmul_real.trans hmul_di.2)

attribute [local irreducible] evalHighTailDI

private theorem evalEntireHighMeshDI_sound
    {n depth : Nat} {R r : URat} {lhsHi : SInt}
    (heval : evalEntireHighMeshDI n depth R r = some lhsHi)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hr : thirdAbsoluteMoment P ≤ r.toReal) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ lhsHi.toReal := by
  unfold evalEntireHighMeshDI at heval
  obtain ⟨hn2_b, heval⟩ := guard_cond_eq_some heval
  have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
  obtain ⟨bp, hbp, heval⟩ := Option.bind_eq_some_iff.mp heval
  obtain ⟨sqNI, hsqN, heval⟩ := Option.bind_eq_some_iff.mp heval
  obtain ⟨midSumHi, hseg, heval⟩ := Option.bind_eq_some_iff.mp heval
  obtain ⟨tailHi, htail, heval⟩ := Option.bind_eq_some_iff.mp heval
  injection heval with heval; subst heval
  obtain ⟨hr1, hR3, hrI_m, ha0_m, hzLo_nn, hzLo_b, hdHi_ge, hdHi0,
    hgHi_ge, hgHi_nn, hsqG_ge, hm4_ge, hm4_nn, hm5_ge, hm5_nn⟩ :=
    computeHighBandParamsDI_sound hbp
  have hzLo_zeta : bp.zLo.toReal ≤ surrogateZeta P :=
    hzLo_b.trans ((antitone_surrogateB hr).trans hP.surrogateB_le_surrogateZeta)
  have hD_raw : thirdAbsoluteMoment P + surrogateEta P ≤ r.toReal + surrogateB r.toReal := by
    have h1 := hP.add_surrogateEta_le_cellFree_raw hsupp hr
    have hsq9 : Real.sqrt (1 + 8) = 3 := by
      rw [show (1 : ℝ) + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq9, max_eq_left (by linarith [hR3])] at h1
    norm_num at h1; exact h1
  have hmid_int := evalHighSegTreeDI_sound depth 4 25 8 hP hsupp hn2 hr hr1 hrI_m ha0_m
    hD_raw hdHi_ge hdHi0 hzLo_nn hzLo_zeta hgHi_ge hgHi_nn hsqG_ge hm4_ge hm4_nn hm5_ge hm5_nn
    (by decide) (by decide) (by decide) hseg
  have h4_8 : ((4 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have h25_8 : ((25 : Nat) : ℝ) / ((8 : Nat) : ℝ) = (25 / 8 : ℝ) := by norm_num
  rw [h4_8, h25_8] at hmid_int
  have hsplit := hP.fourierHighIntegral_le_compensated_split (by omega : 0 < n)
    (by norm_num : (1 / 2 : ℝ) ≤ 25 / 8) hr hzLo_nn hzLo_zeta
  have hsqG_act : Real.sqrt (compensatedSkewCapG r.toReal bp.zLo.toReal) ≤ bp.sqGHi.toReal :=
    (Real.sqrt_le_sqrt hgHi_ge).trans hsqG_ge
  have htail_le := evalHighTailDI_sound hn2 hsqG_act htail
  set totHi := SInt.maxZero (SInt.add midSumHi tailHi)
  have hhigh_tot : fourierHighIntegral P n ≤ totHi.toReal := by
    dsimp [totHi]; rw [SInt.toReal_maxZero, SInt.toReal_add]
    exact (hsplit.trans (add_le_add hmid_int htail_le)).trans (le_max_right 0 _)
  have hhigh_nn : 0 ≤ fourierHighIntegral P n :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : 0 < u := lt_trans (by norm_num) hu
      exact div_nonneg (norm_nonneg _) (by positivity)
  have hsqN_m := DInterval.mem_sqrtChecked hsqN (DInterval.mem_ofNat n)
  exact (mul_le_mul hsqN_m.2 hhigh_tot hhigh_nn ((Real.sqrt_nonneg _).trans hsqN_m.2)).trans
    (DInterval.mem_mul (ptH_mem sqNI.hi) (ptH_mem totHi)).2

attribute [local irreducible] evalEntireHighMeshDI

/-- **Master soundness theorem for `checkEntireHighMeshDI`:**
certifies `√n * fourierHighIntegral P n ≤ target.toReal` for any `StandardizedLaw P`
satisfying `|x| ≤ R.toReal` a.e. and `thirdAbsoluteMoment P ≤ r.toReal`. -/
theorem checkEntireHighMeshDI_sound
    {n depth : Nat} {R r target : URat}
    (hok : checkEntireHighMeshDI n depth R r target = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hr : thirdAbsoluteMoment P ≤ r.toReal) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ target.toReal := by
  unfold checkEntireHighMeshDI at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨htgt_v, hok⟩
  cases heval : evalEntireHighMeshDI n depth R r with
  | none => rw [heval] at hok; cases hok
  | some lhsHi =>
    rw [heval] at hok
    have hlhs := evalEntireHighMeshDI_sound heval hP hsupp hr
    have hble := (SInt.ble_iff_toReal_le _ _).mp hok
    exact hlhs.trans (hble.trans (DInterval.mem_ofURat htgt_v).1)

end IrreducibleHigh
end

/-! ## 3. Kernel-Checked `n = 10` and `n = 11` Band High-Frequency Certificates -/

theorem checkEntireHighMesh_10_B0 :
    checkEntireHighMeshDI 10 8 ⟨23, 10⟩ ⟨11, 10⟩ ⟨69, 200⟩ = true := by
  decide +kernel

theorem checkEntireHighMesh_10_BN :
    checkEntireHighMeshDI 10 8 ⟨12, 5⟩ ⟨23, 20⟩ ⟨93, 250⟩ = true := by
  decide +kernel

theorem checkEntireHighMesh_11_B0 :
    checkEntireHighMeshDI 11 8 ⟨23, 10⟩ ⟨11, 10⟩ ⟨69, 200⟩ = true := by
  decide +kernel

theorem checkEntireHighMesh_11_BN :
    checkEntireHighMeshDI 11 8 ⟨12, 5⟩ ⟨23, 20⟩ ⟨93, 250⟩ = true := by
  decide +kernel

end CompactHigh10To11

noncomputable section

open MeasureTheory

theorem StandardizedLaw.sqrt_ten_mul_fourierHighIntegral_le_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hr : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    Real.sqrt (10 : ℝ) * fourierHighIntegral P 10 ≤ (69 / 200 : ℝ) := by
  have h := CompactHigh10To11.checkEntireHighMeshDI_sound
    CompactHigh10To11.checkEntireHighMesh_10_B0 hP
    (by norm_num [URat.toReal]; exact hsupp)
    (by norm_num [URat.toReal]; exact hr)
  norm_num [URat.toReal] at h
  exact h

theorem StandardizedLaw.sqrt_ten_mul_fourierHighIntegral_le_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hr : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    Real.sqrt (10 : ℝ) * fourierHighIntegral P 10 ≤ (93 / 250 : ℝ) := by
  have h := CompactHigh10To11.checkEntireHighMeshDI_sound
    CompactHigh10To11.checkEntireHighMesh_10_BN hP
    (by norm_num [URat.toReal]; exact hsupp)
    (by norm_num [URat.toReal]; exact hr)
  norm_num [URat.toReal] at h
  exact h

theorem StandardizedLaw.sqrt_eleven_mul_fourierHighIntegral_le_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hr : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    Real.sqrt (11 : ℝ) * fourierHighIntegral P 11 ≤ (69 / 200 : ℝ) := by
  have h := CompactHigh10To11.checkEntireHighMeshDI_sound
    CompactHigh10To11.checkEntireHighMesh_11_B0 hP
    (by norm_num [URat.toReal]; exact hsupp)
    (by norm_num [URat.toReal]; exact hr)
  norm_num [URat.toReal] at h
  exact h

theorem StandardizedLaw.sqrt_eleven_mul_fourierHighIntegral_le_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hr : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    Real.sqrt (11 : ℝ) * fourierHighIntegral P 11 ≤ (93 / 250 : ℝ) := by
  have h := CompactHigh10To11.checkEntireHighMeshDI_sound
    CompactHigh10To11.checkEntireHighMesh_11_BN hP
    (by norm_num [URat.toReal]; exact hsupp)
    (by norm_num [URat.toReal]; exact hr)
  norm_num [URat.toReal] at h
  exact h

end

end BerryEsseen
