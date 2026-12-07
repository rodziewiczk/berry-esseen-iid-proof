module

public import BerryEsseen.Certificates.FiniteCountFast

/-!
# Compact Count-Forest Checker Definitions for `n ∈ {10, 11}` (`CompactCount10To11Defs`)

Extends the configurable slim-leaf count verifier (`BerryEsseen.FiniteCountFast`) with the two
additional moment-contraction leaf filters required by the lower-index count forests at
`n = 10` and `n = 11`:

1. **`checkJointInwardEmptyDI` / `checkJointInwardEmptyDIF` (`.leafJointInward`):**
   certifies that a 5D cell `b : Box5Shift` is empty under `FiniteCountHyp spec P H` using the
   common inward quadratic third-moment lower bound (`common_inward_rho_lower_bound`) against the
   upper envelope `(v + s)^{3/2} ≤ v^{3/2} + (3/2) √v s + (3/8 / √v) s^2` and `ρ ≤ spec.rhoHi`.
2. **`evalRhoVarFloorDI` / `evalRhoVarFloorDIF` (`.leafRhoVariance` and pre-Stage-1 `λ`-floor):**
   tightens the lower noise endpoint `b.lamL` (or certifies emptiness) using the lower third-moment
   bound `spec.rhoLo ≤ ρ` together with `ρ (v + s)^{3/2} = v(1 - 2v) + 3v(s_0 + s_1) - q μ_0 + p μ_1`
   and outward conditional-moment caps `-μ_0 ≤ outer_0 s_0`, `μ_1 ≤ outer_1 s_1`.

Complete real soundness is proved in `BerryEsseen.Certificates.CompactCount10To11Certs`.
-/

@[expose] public section

namespace BerryEsseen.CompactCount10To11

open BerryEsseen.FiniteCountFast

/-! ## 1. Joint Inward Third-Moment Exclusion (`checkJointInwardEmptyDI`) -/

/-- Corner lower bound on `3 p (1 - α) + 3 (1 - p) α - d max(α, 1 - α)` for `d = dS.toReal > 0`. -/
def evalJointBCornerLoDI (pIc aIc : DInterval) (dS : SInt) : SInt :=
  let one := DInterval.ofNat 1
  let oneSubA := DInterval.sub one aIc
  let mHi := SInt.max aIc.hi oneSubA.hi
  let lin := DInterval.add
    (DInterval.mul (DInterval.mulNat 3 pIc) oneSubA)
    (DInterval.mul (DInterval.mulNat 3 (DInterval.sub one pIc)) aIc)
  (DInterval.sub lin (DInterval.mul ⟨dS, dS⟩ ⟨mHi, mHi⟩)).lo

/-- Affine endpoint lower bound on `(1 - α) r_0 + α r_1` for nonnegative `r0Lo, r1Lo`. -/
def evalJointHRootLoDI (aIc : DInterval) (r0Lo r1Lo : SInt) : SInt :=
  let one := DInterval.ofNat 1
  (DInterval.add
    (DInterval.mul (DInterval.sub one aIc) ⟨r0Lo, r0Lo⟩)
    (DInterval.mul aIc ⟨r1Lo, r1Lo⟩)).lo

/-- Evaluates `c0Lo + c1Lo * s + c2Lo * s^2` from below at a point interval `pt`. -/
def evalJointQuadAtLoDI (c0Lo c1Lo c2Lo : SInt) (pt : DInterval) : SInt :=
  (DInterval.add ⟨c0Lo, c0Lo⟩
    (DInterval.add (DInterval.mul ⟨c1Lo, c1Lo⟩ pt)
      (DInterval.mul ⟨c2Lo, c2Lo⟩ (DInterval.sq pt)))).lo

/-- Reference `2^60` interval verifier certifying emptiness of `b : Box5Shift` via the common
inward quadratic third-moment lower bound. -/
def checkJointInwardEmptyDI (spec : FiniteCountSpec) (b : Box5Shift) : Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(spec.valid && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let loI := DInterval.ofURat b.lamL
    let hiI := DInterval.ofURat b.lamU
    let sI := DInterval.divNat ⟨loI.lo, hiI.hi⟩ spec.n
    let lamMaxI := DInterval.ofURat spec.lamMax
    let d0I := DInterval.ofURat spec.d0
    let dCapI := DInterval.ofURat spec.dCap
    let bChI := DInterval.ofURat spec.bCharge
    let gChI := DInterval.ofURat spec.gCharge
    let hChI := DInterval.ofURat spec.hCharge
    let rhI := DInterval.ofURat spec.rhoHi
    if !(lamMaxI.posGuard && gChI.posGuard && vlI.posGuard) then false
    else
      let loPt : DInterval := ⟨loI.lo, loI.lo⟩
      let budHi := (DInterval.sub (DInterval.sub ⟨dCapI.hi, dCapI.hi⟩ bChI)
        (DInterval.mul hChI loPt)).hi
      if SInt.blt budHi SInt.zero then true
      else
        let dAffS := (DInterval.mul d0I (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
        let dBudS := (DInterval.divPos ⟨budHi, budHi⟩ gChI).hi
        let dS := SInt.min dAffS dBudS
        if SInt.blt dS SInt.zero then true
        else
          let dPt : DInterval := ⟨dS, dS⟩
          if !dPt.posGuard then false
          else
            let alI := DInterval.ofURat b.alL
            let ahI := DInterval.ofURat b.alU
            let bLo := SInt.min
              (SInt.min (evalJointBCornerLoDI plI alI dS) (evalJointBCornerLoDI plI ahI dS))
              (SInt.min (evalJointBCornerLoDI puI alI dS) (evalJointBCornerLoDI puI ahI dS))
            let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
            let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
            match DInterval.sqrtChecked (DInterval.sub one plI),
                  DInterval.sqrtChecked puI,
                  DInterval.sqrtChecked (DInterval.pow vhHi 3),
                  DInterval.sqrtChecked vhHi,
                  DInterval.sqrtChecked vlLo with
            | some srQ, some srP, some vh32, some srVh, some srVl =>
              let srQHi : DInterval := ⟨srQ.hi, srQ.hi⟩
              let srPHi : DInterval := ⟨srP.hi, srP.hi⟩
              let srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
              if !(srQHi.posGuard && srPHi.posGuard && srVlLo.posGuard) then false
              else
                let r0Lo := (DInterval.divPos one srQHi).lo
                let r1Lo := (DInterval.divPos one srPHi).lo
                let sumLo := SInt.maxZero
                  (SInt.min (evalJointHRootLoDI alI r0Lo r1Lo) (evalJointHRootLoDI ahI r0Lo r1Lo))
                let hStarLo := (DInterval.sq ⟨sumLo, sumLo⟩).lo
                let hOverDLo := (DInterval.divPos ⟨hStarLo, hStarLo⟩ dPt).lo
                let c0Lo := (DInterval.sub
                  (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                  (DInterval.mul rhI vh32)).lo
                let c1Lo := (DInterval.sub ⟨bLo, bLo⟩
                  (DInterval.divNat (DInterval.mulNat 3
                    (DInterval.mul ⟨rhI.hi, rhI.hi⟩ ⟨srVh.hi, srVh.hi⟩)) 2)).lo
                let den8 := DInterval.mulNat 8 srVlLo
                if !den8.posGuard then false
                else
                  let c2Lo := (DInterval.sub ⟨hOverDLo, hOverDLo⟩
                    (DInterval.divPos (DInterval.mulNat 3 ⟨rhI.hi, rhI.hi⟩) den8)).lo
                  let sLoPt : DInterval := ⟨sI.lo, sI.lo⟩
                  let sHiPt : DInterval := ⟨sI.hi, sI.hi⟩
                  let qMin : SInt :=
                    if SInt.ble c2Lo SInt.zero then
                      SInt.min (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt)
                               (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt)
                    else
                      let c2Pt : DInterval := ⟨c2Lo, c2Lo⟩
                      let dLo := (DInterval.add ⟨c1Lo, c1Lo⟩
                        (DInterval.mulNat 2 (DInterval.mul c2Pt sLoPt))).lo
                      let dHi := (DInterval.add ⟨c1Lo, c1Lo⟩
                        (DInterval.mulNat 2 (DInterval.mul c2Pt sHiPt))).hi
                      if SInt.ble SInt.zero dLo then
                        evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt
                      else if SInt.ble dHi SInt.zero then
                        evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt
                      else
                        let den4 := DInterval.mulNat 4 c2Pt
                        if den4.posGuard then
                          (DInterval.sub ⟨c0Lo, c0Lo⟩
                            (DInterval.divPos (DInterval.sq ⟨c1Lo, c1Lo⟩) den4)).lo
                        else SInt.zero
                  SInt.blt SInt.zero qMin
            | _, _, _, _, _ => false

/-- Strict kernel-fast mirror of `checkJointInwardEmptyDI`. -/
def checkJointInwardEmptyDIF (specValid : Bool) (spec : FiniteCountSpec) (b : Box5Shift) : Bool :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(specValid && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then false
  else
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    forceCountDI (DInterval.ofURat b.pL) fun plI =>
      forceCountDI (DInterval.ofURat b.pU) fun puI =>
        forceCountDI (DInterval.mul plI (DInterval.sub one plI)) fun vLeft =>
          forceCountDI (DInterval.mul puI (DInterval.sub one puI)) fun vRight =>
            forceCountDI ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩ fun vlI =>
              let vhRaw : DInterval :=
                if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
                else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
                      SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
              forceCountDI vhRaw fun vhI =>
                forceCountDI (DInterval.ofURat b.lamL) fun loI =>
                  forceCountDI (DInterval.ofURat b.lamU) fun hiI =>
                    forceCountDI (DInterval.divNat ⟨loI.lo, hiI.hi⟩ spec.n) fun sI =>
                      forceCountDI (DInterval.ofURat spec.lamMax) fun lamMaxI =>
                        forceCountDI (DInterval.ofURat spec.d0) fun d0I =>
                          forceCountDI (DInterval.ofURat spec.dCap) fun dCapI =>
                            forceCountDI (DInterval.ofURat spec.bCharge) fun bChI =>
                              forceCountDI (DInterval.ofURat spec.gCharge) fun gChI =>
                                forceCountDI (DInterval.ofURat spec.hCharge) fun hChI =>
                                  forceCountDI (DInterval.ofURat spec.rhoHi) fun rhI =>
                                    if !(lamMaxI.posGuard && gChI.posGuard && vlI.posGuard) then false
                                    else
                                      let loPt : DInterval := ⟨loI.lo, loI.lo⟩
                                      forceCountSInt (DInterval.sub
                                        (DInterval.sub ⟨dCapI.hi, dCapI.hi⟩ bChI)
                                        (DInterval.mul hChI loPt)).hi fun budHi =>
                                        if SInt.blt budHi SInt.zero then true
                                        else
                                          let dAffS := (DInterval.mul d0I
                                            (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
                                          let dBudS := (DInterval.divPos ⟨budHi, budHi⟩ gChI).hi
                                          forceCountSInt (SInt.min dAffS dBudS) fun dS =>
                                            if SInt.blt dS SInt.zero then true
                                            else
                                              let dPt : DInterval := ⟨dS, dS⟩
                                              if !dPt.posGuard then false
                                              else
                                                forceCountDI (DInterval.ofURat b.alL) fun alI =>
                                                  forceCountDI (DInterval.ofURat b.alU) fun ahI =>
                                                    forceCountSInt (SInt.min
                                                      (SInt.min (evalJointBCornerLoDI plI alI dS)
                                                                (evalJointBCornerLoDI plI ahI dS))
                                                      (SInt.min (evalJointBCornerLoDI puI alI dS)
                                                                (evalJointBCornerLoDI puI ahI dS))) fun bLo =>
                                                      let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                                                      let vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
                                                      match sqrtCheckedF (DInterval.sub one plI),
                                                            sqrtCheckedF puI,
                                                            sqrtCheckedF (fastPowDI vhHi 3),
                                                            sqrtCheckedF vhHi,
                                                            sqrtCheckedF vlLo with
                                                      | some srQ, some srP, some vh32, some srVh, some srVl =>
                                                        let srQHi : DInterval := ⟨srQ.hi, srQ.hi⟩
                                                        let srPHi : DInterval := ⟨srP.hi, srP.hi⟩
                                                        let srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
                                                        if !(srQHi.posGuard && srPHi.posGuard && srVlLo.posGuard) then false
                                                        else
                                                          forceCountSInt (DInterval.divPos one srQHi).lo fun r0Lo =>
                                                            forceCountSInt (DInterval.divPos one srPHi).lo fun r1Lo =>
                                                              forceCountSInt (SInt.maxZero
                                                                (SInt.min (evalJointHRootLoDI alI r0Lo r1Lo)
                                                                          (evalJointHRootLoDI ahI r0Lo r1Lo))) fun sumLo =>
                                                                forceCountSInt (DInterval.sq ⟨sumLo, sumLo⟩).lo fun hStarLo =>
                                                                  forceCountSInt (DInterval.divPos ⟨hStarLo, hStarLo⟩ dPt).lo fun hOverDLo =>
                                                                    forceCountSInt (DInterval.sub
                                                                      (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                                                                      (DInterval.mul rhI vh32)).lo fun c0Lo =>
                                                                      forceCountSInt (DInterval.sub ⟨bLo, bLo⟩
                                                                        (DInterval.divNat (DInterval.mulNat 3
                                                                          (DInterval.mul ⟨rhI.hi, rhI.hi⟩ ⟨srVh.hi, srVh.hi⟩)) 2)).lo fun c1Lo =>
                                                                        let den8 := DInterval.mulNat 8 srVlLo
                                                                        if !den8.posGuard then false
                                                                        else
                                                                          forceCountSInt (DInterval.sub ⟨hOverDLo, hOverDLo⟩
                                                                            (DInterval.divPos (DInterval.mulNat 3 ⟨rhI.hi, rhI.hi⟩) den8)).lo fun c2Lo =>
                                                                            let sLoPt : DInterval := ⟨sI.lo, sI.lo⟩
                                                                            let sHiPt : DInterval := ⟨sI.hi, sI.hi⟩
                                                                            let qMin : SInt :=
                                                                              if SInt.ble c2Lo SInt.zero then
                                                                                SInt.min (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt)
                                                                                         (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt)
                                                                              else
                                                                                let c2Pt : DInterval := ⟨c2Lo, c2Lo⟩
                                                                                let dLo := (DInterval.add ⟨c1Lo, c1Lo⟩
                                                                                  (DInterval.mulNat 2 (DInterval.mul c2Pt sLoPt))).lo
                                                                                let dHi := (DInterval.add ⟨c1Lo, c1Lo⟩
                                                                                  (DInterval.mulNat 2 (DInterval.mul c2Pt sHiPt))).hi
                                                                                if SInt.ble SInt.zero dLo then
                                                                                  evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt
                                                                                else if SInt.ble dHi SInt.zero then
                                                                                  evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt
                                                                                else
                                                                                  let den4 := DInterval.mulNat 4 c2Pt
                                                                                  if den4.posGuard then
                                                                                    (DInterval.sub ⟨c0Lo, c0Lo⟩
                                                                                      (DInterval.divPos (DInterval.sq ⟨c1Lo, c1Lo⟩) den4)).lo
                                                                                  else SInt.zero
                                                                            SInt.blt SInt.zero qMin
                                                      | _, _, _, _, _ => false

theorem checkJointInwardEmptyDIF_eq (spec : FiniteCountSpec) (b : Box5Shift) :
    checkJointInwardEmptyDIF spec.valid spec b = checkJointInwardEmptyDI spec b := by
  unfold checkJointInwardEmptyDIF checkJointInwardEmptyDI
  simp only [forceCountDI_eq, forceCountSInt_eq, sqrtCheckedF_eq, fastPowDI_eq]

/-! ## 2. Third-Moment Variance-Floor Contraction (`evalRhoVarFloorDI`) -/

/-- Corner upper bound on `(3 p + o_0)(1 - α) + (3(1 - p) + o_1) α`. -/
def evalRhoVarCornerHiDI (pIc aIc : DInterval) (o0S o1S : SInt) : SInt :=
  let one := DInterval.ofNat 1
  (DInterval.add
    (DInterval.mul (DInterval.add (DInterval.mulNat 3 pIc) ⟨o0S, o0S⟩) (DInterval.sub one aIc))
    (DInterval.mul (DInterval.add (DInterval.mulNat 3 (DInterval.sub one pIc)) ⟨o1S, o1S⟩) aIc)).hi

/-- Reference `2^60` interval evaluator for the third-moment variance floor:
returns `(true, b.lamL)` when `b` is certified empty, or `(false, lamLNew)` with a valid tightened
lower endpoint `b.lamL ≤ lamLNew ≤ b.lamU` enclosing `n * signNoiseBudget P`. -/
def evalRhoVarFloorDI (spec : FiniteCountSpec) (b : Box5Shift) : Bool × URat :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(spec.valid && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then (false, b.lamL)
  else
    let one := DInterval.ofNat 1
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let hiI := DInterval.ofURat b.lamU
    let o0S := (DInterval.ofURat spec.outer0).hi
    let o1S := (DInterval.ofURat spec.outer1).hi
    let rlI := DInterval.ofURat spec.rhoLo
    if !vlI.posGuard then (false, b.lamL)
    else
      let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
      match DInterval.sqrtChecked vlLo with
      | none => (false, b.lamL)
      | some srVl =>
        let srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
        let rlLo : DInterval := ⟨rlI.lo, rlI.lo⟩
        if !srVlLo.posGuard then (false, b.lamL)
        else
          let half3RlT := DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rlLo srVlLo)) 2
          let monoLhs := (DInterval.add half3RlT (DInterval.mulNat 4 vlLo)).lo
          if !SInt.ble one.hi monoLhs then (false, b.lamL)
          else
            let aLo := (DInterval.sub (DInterval.mul rlLo (DInterval.mul vlLo srVlLo))
              (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))).lo
            if !SInt.blt SInt.zero aLo then (false, b.lamL)
            else
              let alI := DInterval.ofURat b.alL
              let ahI := DInterval.ofURat b.alU
              let linHi := SInt.max
                (SInt.max (evalRhoVarCornerHiDI plI alI o0S o1S)
                          (evalRhoVarCornerHiDI plI ahI o0S o1S))
                (SInt.max (evalRhoVarCornerHiDI puI alI o0S o1S)
                          (evalRhoVarCornerHiDI puI ahI o0S o1S))
              let BHi := (DInterval.sub ⟨linHi, linHi⟩ half3RlT).hi
              if SInt.ble BHi SInt.zero then (true, b.lamL)
              else
                let bPt : DInterval := ⟨BHi, BHi⟩
                if !bPt.posGuard then (false, b.lamL)
                else
                  let flS := (DInterval.mulNat spec.n (DInterval.divPos ⟨aLo, aLo⟩ bPt)).lo
                  if SInt.blt hiI.hi flS then (true, b.lamL)
                  else if flS.neg || hiI.lo.neg then (false, b.lamL)
                  else
                    let flMag := Nat.min flS.mag hiI.lo.mag
                    let flU : URat := ⟨flMag, prawitzGridScale⟩
                    let lamLNew := if URat.ltVal b.lamL flU then flU else b.lamL
                    (false, lamLNew)

/-- Strict kernel-fast mirror of `evalRhoVarFloorDI`. -/
def evalRhoVarFloorDIF (specValid : Bool) (spec : FiniteCountSpec) (b : Box5Shift) :
    Bool × URat :=
  let uL := uShiftToSRat b.uShiftL
  let uU := uShiftToSRat b.uShiftU
  let box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  if !(specValid && box5.validGen &&
       URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
       URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) then (false, b.lamL)
  else
    let one := DInterval.ofNat 1
    forceCountDI (DInterval.ofURat b.pL) fun plI =>
      forceCountDI (DInterval.ofURat b.pU) fun puI =>
        forceCountDI (DInterval.mul plI (DInterval.sub one plI)) fun vLeft =>
          forceCountDI (DInterval.mul puI (DInterval.sub one puI)) fun vRight =>
            forceCountDI ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩ fun vlI =>
              forceCountDI (DInterval.ofURat b.lamU) fun hiI =>
                forceCountSInt (DInterval.ofURat spec.outer0).hi fun o0S =>
                  forceCountSInt (DInterval.ofURat spec.outer1).hi fun o1S =>
                    forceCountDI (DInterval.ofURat spec.rhoLo) fun rlI =>
                      if !vlI.posGuard then (false, b.lamL)
                      else
                        let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
                        match sqrtCheckedF vlLo with
                        | none => (false, b.lamL)
                        | some srVl =>
                          let srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
                          let rlLo : DInterval := ⟨rlI.lo, rlI.lo⟩
                          if !srVlLo.posGuard then (false, b.lamL)
                          else
                            forceCountDI (DInterval.divNat
                              (DInterval.mulNat 3 (DInterval.mul rlLo srVlLo)) 2) fun half3RlT =>
                              forceCountSInt (DInterval.add half3RlT
                                (DInterval.mulNat 4 vlLo)).lo fun monoLhs =>
                                if !SInt.ble one.hi monoLhs then (false, b.lamL)
                                else
                                  forceCountSInt (DInterval.sub
                                    (DInterval.mul rlLo (DInterval.mul vlLo srVlLo))
                                    (DInterval.mul vlLo
                                      (DInterval.sub one (DInterval.mulNat 2 vlLo)))).lo fun aLo =>
                                    if !SInt.blt SInt.zero aLo then (false, b.lamL)
                                    else
                                      forceCountDI (DInterval.ofURat b.alL) fun alI =>
                                        forceCountDI (DInterval.ofURat b.alU) fun ahI =>
                                          forceCountSInt (SInt.max
                                            (SInt.max (evalRhoVarCornerHiDI plI alI o0S o1S)
                                                      (evalRhoVarCornerHiDI plI ahI o0S o1S))
                                            (SInt.max (evalRhoVarCornerHiDI puI alI o0S o1S)
                                                      (evalRhoVarCornerHiDI puI ahI o0S o1S))) fun linHi =>
                                            forceCountSInt (DInterval.sub ⟨linHi, linHi⟩ half3RlT).hi fun BHi =>
                                              if SInt.ble BHi SInt.zero then (true, b.lamL)
                                              else
                                                let bPt : DInterval := ⟨BHi, BHi⟩
                                                if !bPt.posGuard then (false, b.lamL)
                                                else
                                                  forceCountSInt (DInterval.mulNat spec.n
                                                    (DInterval.divPos ⟨aLo, aLo⟩ bPt)).lo fun flS =>
                                                    if SInt.blt hiI.hi flS then (true, b.lamL)
                                                    else if flS.neg || hiI.lo.neg then (false, b.lamL)
                                                    else
                                                      forceCountNat (Nat.min flS.mag hiI.lo.mag) fun flMag =>
                                                        let flU : URat := ⟨flMag, prawitzGridScale⟩
                                                        let lamLNew := if URat.ltVal b.lamL flU then flU else b.lamL
                                                        (false, lamLNew)

theorem evalRhoVarFloorDIF_eq (spec : FiniteCountSpec) (b : Box5Shift) :
    evalRhoVarFloorDIF spec.valid spec b = evalRhoVarFloorDI spec b := by
  unfold evalRhoVarFloorDIF evalRhoVarFloorDI
  simp only [forceCountDI_eq, forceCountSInt_eq, forceCountNat_eq, sqrtCheckedF_eq]

/-! ## 3. `SlimCountTree1011` AST & Chunked Strict Kernel-Fast Evaluator -/

/-- Compact count-partition tree for `n ∈ {10, 11}`, extending `SlimLeafCert` with parameterless
`.leafJointInward` and `.leafRhoVariance` leaves. -/
inductive SlimCountTree1011 where
  | leafJointInward : SlimCountTree1011
  | leafRhoVariance : SlimCountTree1011
  | leaf (sc : SlimLeafCert) : SlimCountTree1011
  | split (axis : Nat) (left right : SlimCountTree1011) : SlimCountTree1011

def checkSlimTree1011AuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval)
    (quarticKF sigma10F : DInterval) (expTbl : List (Option DInterval)) (pCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) :
    SlimCountTree1011 → Bool
  | .leafJointInward =>
    forceCountBool (Nat.ble k spec.n && checkJointInwardEmptyDIF specValid spec curBox) id
  | .leafRhoVariance =>
    forceCountBool (Nat.ble k spec.n && (evalRhoVarFloorDIF specValid spec curBox).1) id
  | .leaf sc =>
    let (isEmpty, lamLNew) := evalRhoVarFloorDIF specValid spec curBox
    if isEmpty then
      forceCountBool (Nat.ble k spec.n) id
    else
      forceURat lamLNew fun lamLF =>
        forceCountBool
          (checkSlimLeafDIF sc.ownZs sc.incZs sc.mgfHorizon sc.useCent
            phi0F sqrtNOpt quarticKF sigma10F expTbl pCache specValid spec k
            { curBox with lamL := lamLF } sc.cert) id
  | .split axis left right =>
    match splitBox5ShiftMidF curBox axis with
    | none => false
    | some (lBox, rBox) =>
      if Nat.beq axis 0 then
        forceProbSlabCacheCPS (buildProbSlabCache spec.n lBox.pL lBox.pU) fun lCache =>
          forceCountBool (checkSlimTree1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl lCache
              specValid spec k lBox left) fun okL =>
            if okL then
              forceProbSlabCacheCPS (buildProbSlabCache spec.n rBox.pL rBox.pU) fun rCache =>
                checkSlimTree1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rCache
                  specValid spec k rBox right
            else false
      else
        forceCountBool (checkSlimTree1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache
            specValid spec k lBox left) fun okL =>
          if okL then
            checkSlimTree1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl pCache
              specValid spec k rBox right
          else false

def checkSlimRoots1011AuxF (phi0F : DInterval) (sqrtNOpt : Option DInterval)
    (quarticKF sigma10F : DInterval) (expTbl : List (Option DInterval)) (rootCache : ProbSlabCache)
    (specValid : Bool) (spec : FiniteCountSpec) (rootBox : Box5Shift) :
    Nat → List SlimCountTree1011 → Bool
  | k, [] => Nat.beq k (Nat.add spec.n 1)
  | k, t :: ts =>
    if Nat.ble k spec.n then
      forceCountBool (checkSlimTree1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache
          specValid spec k rootBox t) fun ok =>
        if ok then
          forceCountNat (Nat.add k 1) fun k1 =>
            checkSlimRoots1011AuxF phi0F sqrtNOpt quarticKF sigma10F expTbl rootCache
              specValid spec rootBox k1 ts
        else false
    else false

/-- Evaluates a single `SlimCountTree1011` subtree `(k, curBox, t)` using pre-forced global constants. -/
def checkSlimSubtree1011Fast (sqrtNOpt : Option DInterval) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) (t : SlimCountTree1011) : Bool :=
  checkSlimTree1011AuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
    globalExpNegTbl pCache true spec k curBox t

/-- Subtree composition along any non-probability axis (`axis ≠ 0`). -/
theorem checkSlimSubtree1011Fast_split_non0 {sqrtNOpt : Option DInterval} {pCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {axis : Nat} {left right : SlimCountTree1011}
    (hax : Nat.beq axis 0 = false)
    (hsp : splitBox5ShiftMidF curBox axis = some (lBox, rBox))
    (hL : checkSlimSubtree1011Fast sqrtNOpt pCache spec k lBox left = true)
    (hR : checkSlimSubtree1011Fast sqrtNOpt pCache spec k rBox right = true) :
    checkSlimSubtree1011Fast sqrtNOpt pCache spec k curBox (.split axis left right) = true := by
  unfold checkSlimSubtree1011Fast at *
  unfold checkSlimTree1011AuxF
  rw [hsp, hax]
  simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq, hL, hR]

/-- Subtree composition along the probability axis (`axis = 0`). -/
theorem checkSlimSubtree1011Fast_split_ax0 {sqrtNOpt : Option DInterval}
    {pCache lCache rCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {left right : SlimCountTree1011}
    (hsp : splitBox5ShiftMidF curBox 0 = some (lBox, rBox))
    (hlc : lCache = buildProbSlabCache spec.n lBox.pL lBox.pU)
    (hrc : rCache = buildProbSlabCache spec.n rBox.pL rBox.pU)
    (hL : checkSlimSubtree1011Fast sqrtNOpt lCache spec k lBox left = true)
    (hR : checkSlimSubtree1011Fast sqrtNOpt rCache spec k rBox right = true) :
    checkSlimSubtree1011Fast sqrtNOpt pCache spec k curBox (.split 0 left right) = true := by
  unfold checkSlimSubtree1011Fast at *
  unfold checkSlimTree1011AuxF
  rw [hsp]
  change (if true then _ else _) = true
  simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq, ← hlc, ← hrc, hL, hR]

/-- Root-list step lemma for assembling `checkSlimRoots1011AuxF` from individual root theorems. -/
theorem checkSlimRoots1011Fast_cons {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    {spec : FiniteCountSpec} {rootBox : Box5Shift} {k k1 : Nat}
    {t : SlimCountTree1011} {ts : List SlimCountTree1011}
    (hle : Nat.ble k spec.n = true)
    (hk1 : Nat.add k 1 = k1)
    (ht : checkSlimSubtree1011Fast sqrtNOpt rootCache spec k rootBox t = true)
    (hts : checkSlimRoots1011AuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k1 ts = true) :
    checkSlimRoots1011AuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec rootBox k (t :: ts) = true := by
  unfold checkSlimRoots1011AuxF
  unfold checkSlimSubtree1011Fast at ht
  simp only [hle, ↓reduceIte, forceCountBool_eq, ht, forceCountNat_eq, hk1, hts]

/-- Strict C++ kernel-fast verifier for `SlimCountTree1011` forests. -/
def checkSlimCountForest1011Fast (spec : FiniteCountSpec) (roots : List SlimCountTree1011) : Bool :=
  forceCountBool spec.valid fun sv =>
    sv &&
    Nat.beq roots.length (Nat.add spec.n 1) &&
    forceOptDICPS (sqrtCheckedF (DInterval.ofNat spec.n)) fun sqrtNOpt =>
      let rootBox := spec.rootBoxShift
      forceProbSlabCacheCPS (buildProbSlabCache spec.n rootBox.pL rootBox.pU) fun rootCache =>
        checkSlimRoots1011AuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
          globalExpNegTbl rootCache sv spec rootBox 0 roots

/-- Assembles `checkSlimCountForest1011Fast spec roots = true` from pre-evaluated `sqrtNOpt` and `rootCache`. -/
theorem checkSlimCountForest1011Fast_of_parts {spec : FiniteCountSpec}
    {roots : List SlimCountTree1011}
    {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    (hsv : spec.valid = true)
    (hlen : Nat.beq roots.length (Nat.add spec.n 1) = true)
    (hsq : sqrtNOpt = sqrtCheckedF (DInterval.ofNat spec.n))
    (hrc : rootCache = buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU)
    (hroots : checkSlimRoots1011AuxF globalPhi0F sqrtNOpt globalQuarticKF globalSigma10F
      globalExpNegTbl rootCache true spec spec.rootBoxShift 0 roots = true) :
    checkSlimCountForest1011Fast spec roots = true := by
  unfold checkSlimCountForest1011Fast
  simp only [forceCountBool_eq, hsv, hlen, Bool.true_and, forceOptDICPS_eq,
    forceProbSlabCacheCPS_eq, ← hsq, ← hrc, hroots]

end BerryEsseen.CompactCount10To11
