module

public import BerryEsseen.Certificates.SupportPrawitzData
public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Analysis.SupportPrawitzMajorants

/-!
# Verified Bounded-Support & Two-Corner Prawitz Checker (`SupportPrawitzChecker`)

This module implements the pure kernel-reducible (`Bool` / `Nat` / `URat` / `SInt` /
`DInterval` / `Jet2`) certificate verifier and complete real soundness theorems for
bounded-support finite Fourier exclusions (`j:finite:small-fourier` and
`j:finite:two-corners`):

1. **Upgraded elementary & kernel 2-jet enclosures:**
   - `DInterval.expNegFourChecked` and `Jet2.expNegFourChecked` extending `exp(-s)`
     to `s ∈ [0, 4]` (`c * t ≤ 2√2`), plus `sharpenedTail4UpperChecked`.
   - `Jet2.cotSurplusLChecked` enclosing `cotSurplusRationalL` on `[0, 6/5]`, powering
     `Jet2.sharpKernelModeChecked` (`.upper` on `[31/50, 1)`) and
     `Jet2.sharpNormalCorrChecked` (rational surplus on `(0, 19/50]` and exact trig
     above `19/50` so any `τ ∈ (0, 1)` is supported).
   - Degree-15 divided-`u^3` 2-jets `Jet2.quadSubExpDivCubeChecked` and
     `Jet2.cosSubQuadDivCubeChecked` with certified `j = 0, 1, 2` remainders.
2. **Unified real-part, modulus, geometric, and two-corner low/high panel evaluators:**
   - Cancellation-free `(δ_0, δ_1)` residual 2-jets (`ReLoMode`, `ReHiMode`),
     `u^3`-factored `geom` difference 2-jets with `2^{-40}` radicand regularization,
     and stepped `twoCorner` recurrence `evalTwoCornerNsAux` integrated by
     `quadTwoCornerUpper` (`setIntegral_Ioc_max_le_two_corner_quad`).
3. **Subcell `(h, |β|)` feasibility, signwise Hankel `M_4`, and cover soundness:**
   - `computeStripDBaseHi`, `computeSubcellBounds`, `checkSupportSubcellSpec` (plus
     16-panel chunked `checkSupportSubcellSpec_of_chunks`), `checkSupportHGroupSpec`,
     `checkSupportStripSpec`, and `checkSupportCoverSpec`, culminating in
     `StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec`.
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Pure Kernel-Reducible Evaluators and Checkers -/

/-- Exact `2^60`-grid point interval `[2^{-40}, 2^{-40}]` (`1048576 / 2^60 = 2^{-40}`),
guaranteeing strict positive radicands (`4 * (√rad)^3 ≥ 4 * 2^{-60} > 0`) in `Jet2.sqrtChecked`. -/
@[inline] def reg2m40I : DInterval :=
  ⟨⟨false, 1048576⟩, ⟨false, 1048576⟩⟩

/-- Strict denominator validity on `SupportModulusMode`. -/
def SupportModulusMode.valid : SupportModulusMode → Bool
  | .one => true
  | .line => true
  | .curve => true
  | .coord _ _ reSq => reSq.valid

/-- Strict denominator validity on `SupportLowMode`. -/
def SupportLowMode.valid : SupportLowMode → Bool
  | .darboux => true
  | .geom modMode _ _ _ errSq => modMode.valid && errSq.valid
  | .twoCorner _ _ _ => true

/-- Strict denominator validity on `SupportLowPanelSpec`. -/
def SupportLowPanelSpec.valid (p : SupportLowPanelSpec) : Bool :=
  p.tL.valid && p.tR.valid && p.mode.valid

/-- Strict denominator validity on `SupportHighPanelSpec`. -/
def SupportHighPanelSpec.valid (p : SupportHighPanelSpec) : Bool :=
  p.tL.valid && p.tR.valid &&
    match p.smooth with
    | none => true
    | some (modMode, _) => modMode.valid

/-- Checked outward enclosure of `Real.exp (-s)` on `s ∈ [0, 4]` via `(exp(-(s / 4))^2)^2`. -/
def DInterval.expNegFourChecked (x : DInterval) : Option DInterval :=
  match DInterval.expNegUnitChecked (DInterval.divNat x 4) with
  | none => none
  | some eq => some (DInterval.sq (DInterval.sq eq))

/-- Checked 2-jet enclosure of `t ↦ Real.exp (-F t)` on `F(t) ∈ [0, 4]`. -/
def Jet2.expNegFourChecked (J : Jet2) : Option Jet2 :=
  match DInterval.expNegFourChecked J.v with
  | none => none
  | some e =>
    some ⟨e,
      DInterval.mul (DInterval.neg e) J.d,
      DInterval.mul e (DInterval.sub (DInterval.sq J.d) J.dd)⟩

/-- Sharpened Gaussian tail upper bound supporting `(c * tau)^2 / 2 ∈ (0, 4]`. -/
def sharpenedTail4UpperChecked (n : Nat) (c tau : URat) : Option SInt :=
  if Nat.ble 1 n && c.pos && tau.pos then
    let uI := DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩
    let halfSq := DInterval.divNat (DInterval.sq uI) 2
    match DInterval.expNegFourChecked halfSq with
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

/-- Outward interval for `(-1)^(k + 1) / (2^k * k!)` (`quadSubExpDivCubePoly` coefficient). -/
def qseCoefI (k : Nat) : DInterval :=
  let p := DInterval.ofURat ⟨1, Nat.mul (pow2Nat k) (factNat k)⟩
  if Nat.beq (Nat.mod (Nat.add k 1) 2) 0 then p else DInterval.neg p

/-- Pre-evaluated `qseCoefI k` table for `k = 2, ..., 9`. -/
def qseCoefVal : Nat → DInterval
  | 2 => ⟨⟨true, 144115188075855872⟩, ⟨true, 144115188075855872⟩⟩
  | 3 => ⟨⟨false, 24019198012642645⟩, ⟨false, 24019198012642646⟩⟩
  | 4 => ⟨⟨true, 3002399751580331⟩, ⟨true, 3002399751580330⟩⟩
  | 5 => ⟨⟨false, 300239975158033⟩, ⟨false, 300239975158034⟩⟩
  | 6 => ⟨⟨true, 25019997929837⟩, ⟨true, 25019997929836⟩⟩
  | 7 => ⟨⟨false, 1787142709274⟩, ⟨false, 1787142709275⟩⟩
  | 8 => ⟨⟨true, 111696419330⟩, ⟨true, 111696419329⟩⟩
  | 9 => ⟨⟨false, 6205356629⟩, ⟨false, 6205356630⟩⟩
  | k => qseCoefI k

/-- Horner evaluator for `∑_{k=2}^9 qseCoef_k * (u^2)^(k - 2)` (`m = 7`). -/
def qseHornerAux (u2Jet : Jet2) : Nat → Jet2
  | 0 => Jet2.const (qseCoefVal 9)
  | j + 1 =>
    Jet2.add (Jet2.mul (qseHornerAux u2Jet j) u2Jet)
      (Jet2.const (qseCoefVal (Nat.sub 8 j)))

/-- Checked degree-15 2-jet of `t ↦ quadSubExpDivCubeReal (c * t)` on `[a, b]` (`0 < a ≤ b`, `0 < c`). -/
def Jet2.quadSubExpDivCubeChecked (a b c : URat) : Option Jet2 :=
  if a.pos && b.valid && c.pos && URat.leVal a b then
    let bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
    let uJet := Jet2.scaleVar a b c
    let u2Jet := Jet2.sq uJet
    let polyJet := Jet2.mul uJet (qseHornerAux u2Jet 7)
    let cI := DInterval.ofURat c
    let uMaxI := DInterval.ofURat bc
    let denom : Nat := 3715891200
    let uMax15 := DInterval.pow uMaxI 15
    let uMax16 := DInterval.mul uMax15 uMaxI
    let uMax17 := DInterval.mul uMax16 uMaxI
    let e0 := (DInterval.divNat uMax17 denom).hi
    let e1 := (DInterval.divNat (DInterval.mulNat 23 (DInterval.mul cI uMax16)) denom).hi
    let e2 := (DInterval.divNat (DInterval.mulNat 472 (DInterval.mul (DInterval.sq cI) uMax15)) denom).hi
    let remJet : Jet2 := ⟨⟨SInt.negate e0, e0⟩, ⟨SInt.negate e1, e1⟩, ⟨SInt.negate e2, e2⟩⟩
    (Jet2.add polyJet remJet).letForce fun out => some out
  else none

/-- Outward interval for `(-1)^k / (2k)!` (`cosSubQuadDivCubePoly` coefficient). -/
def csqCoefI (k : Nat) : DInterval :=
  let p := DInterval.ofURat ⟨1, factNat (Nat.mul 2 k)⟩
  if Nat.beq (Nat.mod k 2) 0 then p else DInterval.neg p

/-- Pre-evaluated `csqCoefI k` table for `k = 2, ..., 9`. -/
def csqCoefVal : Nat → DInterval
  | 2 => ⟨⟨false, 48038396025285290⟩, ⟨false, 48038396025285291⟩⟩
  | 3 => ⟨⟨true, 1601279867509510⟩, ⟨true, 1601279867509509⟩⟩
  | 4 => ⟨⟨false, 28594283348384⟩, ⟨false, 28594283348385⟩⟩
  | 5 => ⟨⟨true, 317714259427⟩, ⟨true, 317714259426⟩⟩
  | 6 => ⟨⟨false, 2406926207⟩, ⟨false, 2406926208⟩⟩
  | 7 => ⟨⟨true, 13224870⟩, ⟨true, 13224869⟩⟩
  | 8 => ⟨⟨false, 55103⟩, ⟨false, 55104⟩⟩
  | 9 => ⟨⟨true, 181⟩, ⟨true, 180⟩⟩
  | k => csqCoefI k

/-- Horner evaluator for `∑_{k=2}^9 csqCoef_k * (u^2)^(k - 2)` (`m = 7`). -/
def csqHornerAux (u2Jet : Jet2) : Nat → Jet2
  | 0 => Jet2.const (csqCoefVal 9)
  | j + 1 =>
    Jet2.add (Jet2.mul (csqHornerAux u2Jet j) u2Jet)
      (Jet2.const (csqCoefVal (Nat.sub 8 j)))

/-- Checked degree-15 2-jet of `t ↦ cosSubQuadDivCubeReal (c * t)` on `[a, b]` (`0 < a ≤ b`, `0 < c`). -/
def Jet2.cosSubQuadDivCubeChecked (a b c : URat) : Option Jet2 :=
  if a.pos && b.valid && c.pos && URat.leVal a b then
    let bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
    let uJet := Jet2.scaleVar a b c
    let u2Jet := Jet2.sq uJet
    let polyJet := Jet2.mul uJet (csqHornerAux u2Jet 7)
    let cI := DInterval.ofURat c
    let uMaxI := DInterval.ofURat bc
    let denom : Nat := 3715891200
    let uMax15 := DInterval.pow uMaxI 15
    let uMax16 := DInterval.mul uMax15 uMaxI
    let uMax17 := DInterval.mul uMax16 uMaxI
    let e0 := (DInterval.divNat uMax17 denom).hi
    let e1 := (DInterval.divNat (DInterval.mulNat 23 (DInterval.mul cI uMax16)) denom).hi
    let e2 := (DInterval.divNat (DInterval.mulNat 512 (DInterval.mul (DInterval.sq cI) uMax15)) denom).hi
    let remJet : Jet2 := ⟨⟨SInt.negate e0, e0⟩, ⟨SInt.negate e1, e1⟩, ⟨SInt.negate e2, e2⟩⟩
    (Jet2.add polyJet remJet).letForce fun out => some out
  else none

/-- Checked 2-jet of `cotSurplusRationalL` on `[0, 6 / 5]`. -/
def Jet2.cotSurplusLChecked (X : Jet2) : Option Jet2 :=
  if X.v.nonnegGuard && SInt.ble X.v.hi (DInterval.ofURat ⟨6, 5⟩).lo then
    let X2 := Jet2.sq X
    let X4 := Jet2.sq X2
    let X6 := Jet2.mul X4 X2
    let numFac := Jet2.add
      (Jet2.sub (Jet2.const (DInterval.ofURat ⟨1, 3⟩)) (Jet2.divNat X2 30))
      (Jet2.divNat X4 840)
    let num := Jet2.mul X numFac
    let den := Jet2.sub
      (Jet2.add (Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.divNat X2 6))
        (Jet2.divNat X4 120))
      (Jet2.divNat X6 5040)
    Jet2.divPosChecked num den
  else none

/-- Sharpened whole-panel `‖prawitzKernelK2 t‖` 2-jet on `[a, b] ⊂ (0, 1)` (using
`cotSurplusRationalL` in `.upper` mode across `[31 / 50, 1)`). -/
def Jet2.sharpKernelModeChecked (a b : URat) (mode : KernelMode) : Option Jet2 :=
  match mode with
  | .exact => Jet2.kernelModeChecked a b .exact
  | .upper =>
    if a.pos && URat.ltVal b ⟨1, 1⟩ && URat.leVal a b && URat.leVal ⟨31, 50⟩ a then
      let tJet := Jet2.var a b
      let oneJet := Jet2.const (DInterval.ofNat 1)
      let rJet := Jet2.sub oneJet tJet
      match Jet2.cotSurplusLChecked (Jet2.mul (Jet2.const DInterval.pi) rJet) with
      | none => none
      | some cotJet =>
        match Jet2.sqrtChecked (Jet2.add oneJet (Jet2.sq cotJet)) with
        | none => none
        | some sqJet => (Jet2.mul rJet sqJet).letForce fun out => some out
    else none

/-- Sharpened whole-panel `‖prawitzKernelK2 t - I / (π t)‖` 2-jet on `[a, b] ⊂ (0, 1)`:
uses `cotSurplusRationalL (π t)` when `useRational = true` (`b ≤ 19 / 50`) and exact
trigonometric evaluation when `useRational = false` (supporting arbitrary `τ ∈ (0, 1)`). -/
def Jet2.sharpNormalCorrChecked (useRational : Bool) (a b : URat) : Option Jet2 :=
  if a.pos && URat.ltVal b ⟨1, 1⟩ && URat.leVal a b then
    let tJet := Jet2.var a b
    let oneJet := Jet2.const (DInterval.ofNat 1)
    let rJet := Jet2.sub oneJet tJet
    let pitJet := Jet2.mul (Jet2.const DInterval.pi) tJet
    if useRational then
      match Jet2.cotSurplusLChecked pitJet with
      | none => none
      | some cotJet =>
        match Jet2.sqrtChecked (Jet2.add oneJet (Jet2.sq cotJet)) with
        | none => none
        | some sqJet => (Jet2.mul rJet sqJet).letForce fun out => some out
    else
      match Jet2.sinCosChecked pitJet, Jet2.invPosChecked pitJet with
      | some (sJet, cJet), some invPitJet =>
        match Jet2.divPosChecked (Jet2.mul rJet cJet) sJet with
        | none => none
        | some quotJet =>
          let imJet := Jet2.sub (Jet2.add quotJet (Jet2.const DInterval.invPiVal)) invPitJet
          Jet2.sqrtChecked (Jet2.add (Jet2.sq rJet) (Jet2.sq imJet))
      | _, _ => none
  else none

/-- Divided-`u^3` lower real-part residual 2-jet `δ_0(t)` such that
`exp(-u^2 / 2) + u^3 * δ_0(t) ≤ (marginalCharFun P u).re`. -/
def evalDeltaLoJet (a b c rhoLo R : URat) (uJet qseJet : Jet2) (mode : ReLoMode) :
    Option Jet2 :=
  match mode with
  | .cos =>
    if SInt.ble uJet.v.hi DInterval.pi.lo then
      match Jet2.cosSubQuadDivCubeChecked a b c with
      | none => none
      | some csqJet => (Jet2.add csqJet qseJet).letForce fun out => some out
    else none
  | .poly6 =>
    let rSqI := DInterval.sq (DInterval.ofURat R)
    let u2Jet := Jet2.sq uJet
    let ru2Jet := Jet2.mul (Jet2.const rSqI) u2Jet
    if SInt.ble ru2Jet.v.hi (DInterval.ofNat 30).lo then
      let rhoLoSqI := DInterval.sq (DInterval.ofURat rhoLo)
      let facJet := Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.divNat ru2Jet 30)
      let termJet := Jet2.divNat (Jet2.mul (Jet2.const rhoLoSqI) (Jet2.mul uJet facJet)) 24
      (Jet2.add qseJet termJet).letForce fun out => some out
    else none

/-- Divided-`u^3` upper real-part residual 2-jet `δ_1(t)` such that
`(marginalCharFun P u).re ≤ exp(-u^2 / 2) + u^3 * δ_1(t)`. -/
def evalDeltaHiJet (a b c rhoHi : URat) (m4Pt : DInterval) (uJet qseJet : Jet2)
    (mode : ReHiMode) : Option Jet2 :=
  match mode with
  | .cosAdd =>
    if SInt.ble uJet.v.hi DInterval.pi.lo then
      match Jet2.cosSubQuadDivCubeChecked a b c with
      | none => none
      | some csqJet =>
        let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
        let deltaDiv6 := DInterval.divNat (DInterval.ofURat rSub1) 6
        (Jet2.add (Jet2.add csqJet qseJet) (Jet2.const deltaDiv6)).letForce fun out => some out
    else none
  | .poly4 =>
    let termJet := Jet2.divNat (Jet2.mul (Jet2.const m4Pt) uJet) 24
    (Jet2.add qseJet termJet).letForce fun out => some out

/-- Direct real-part lower-bound 2-jet `reLo(t) ≤ (marginalCharFun P (c * t)).re` for `.coord`. -/
def evalReLoJet (c rhoLo R : URat) (uJet : Jet2) (mode : ReLoMode) : Option Jet2 :=
  let _ := c
  match mode with
  | .cos =>
    if SInt.ble uJet.v.hi DInterval.pi.lo then
      match Jet2.sinCosChecked uJet with
      | none => none
      | some (_, co) => some co
    else none
  | .poly6 =>
    let rSqI := DInterval.sq (DInterval.ofURat R)
    let u2Jet := Jet2.sq uJet
    let ru2Jet := Jet2.mul (Jet2.const rSqI) u2Jet
    if SInt.ble ru2Jet.v.hi (DInterval.ofNat 30).lo then
      let oneJ := Jet2.const (DInterval.ofNat 1)
      let rhoLoSqI := DInterval.sq (DInterval.ofURat rhoLo)
      let facJet := Jet2.sub oneJ (Jet2.divNat ru2Jet 30)
      let u4Jet := Jet2.sq u2Jet
      let fourthTerm := Jet2.divNat (Jet2.mul (Jet2.const rhoLoSqI) (Jet2.mul u4Jet facJet)) 24
      (Jet2.add (Jet2.sub oneJ (Jet2.divNat u2Jet 2)) fourthTerm).letForce fun out => some out
    else none

/-- Direct real-part upper-bound 2-jet `(marginalCharFun P (c * t)).re ≤ reHi(t)` for `.coord`. -/
def evalReHiJet (rhoHi : URat) (m4Pt : DInterval) (uJet : Jet2) (mode : ReHiMode) :
    Option Jet2 :=
  match mode with
  | .cosAdd =>
    if SInt.ble uJet.v.hi DInterval.pi.lo then
      match Jet2.sinCosChecked uJet with
      | none => none
      | some (_, co) =>
        let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
        let incCoeff := DInterval.divNat (DInterval.ofURat rSub1) 6
        let inc := Jet2.mul (Jet2.const incCoeff) (Jet2.pow uJet 3)
        (Jet2.add co inc).letForce fun out => some out
    else none
  | .poly4 =>
    let oneJ := Jet2.const (DInterval.ofNat 1)
    let u2Jet := Jet2.sq uJet
    let u4Jet := Jet2.sq u2Jet
    let fourthTerm := Jet2.divNat (Jet2.mul (Jet2.const m4Pt) u4Jet) 24
    (Jet2.add (Jet2.sub oneJ (Jet2.divNat u2Jet 2)) fourthTerm).letForce fun out => some out

/-- Evaluates the bounded-support modulus majorant 2-jet on `[a, b]` (`checkSqGuard = true`
on the full panel `[a, b]` and `false` on the midpoint `[mid, mid]`). -/
def evalSupportModulusJet (checkSqGuard : Bool) (a b rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (mode : SupportModulusMode) : Option Jet2 :=
  if a.valid && b.valid && rhoLo.valid && rhoHi.valid && R.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi && mode.valid then
    let uJet := Jet2.scaleVar a b c
    let oneJ := Jet2.const (DInterval.ofNat 1)
    match mode with
    | .one => some oneJ
    | .line =>
      let coeffI := DInterval.mul (DInterval.mulNat 2 (DInterval.ofURat ⟨62, 625⟩)) dPt
      let rad := Jet2.add (Jet2.sub oneJ (Jet2.sq uJet))
        (Jet2.mul (Jet2.const coeffI) (Jet2.pow uJet 3))
      Jet2.sqrtChecked rad
    | .curve =>
      let dSq := DInterval.sq dPt
      let z := Jet2.mul (Jet2.const dPt) uJet
      if (!checkSqGuard ||
          (SInt.ble (DInterval.ofNat 4).lo z.v.lo &&
           SInt.ble z.v.hi DInterval.twoPiLoVal)) && dSq.posGuard then
        match Jet2.sinCosChecked z with
        | none => none
        | some (_, cosZ) =>
          let coeffI := DInterval.divPos (DInterval.mulNat 2 a0I) dSq
          let rad := Jet2.sub oneJ (Jet2.mul (Jet2.const coeffI) (Jet2.sub oneJ cosZ))
          Jet2.sqrtChecked rad
      else none
    | .coord reLo reHi reSq =>
      match evalReLoJet c rhoLo R uJet reLo, evalReHiJet rhoHi m4Pt uJet reHi with
      | some loJ, some hiJ =>
        let optSq : Option Jet2 :=
          if checkSqGuard then
            evalSqChoiceChecked loJ hiJ (DInterval.add loJ.v hiJ.v) reSq
          else
            some (evalSqChoiceUnchecked loJ hiJ reSq)
        match optSq with
        | none => none
        | some reSqJ =>
          let u6J := Jet2.sq (Jet2.pow uJet 3)
          let imagJ := Jet2.mul (Jet2.const jsqPt) u6J
          Jet2.sqrtChecked (Jet2.add (Jet2.add reSqJ imagJ) (Jet2.const reg2m40I))
      | _, _ => none
  else none

/-- Convex-trapezoid + curvature quadrature upper bound for `∫_{Ioc a b} max (F₀ t) (F₁ t) dt`,
intersected with whole-panel Darboux `width * max 0 (max full0.v.hi full1.v.hi)`. -/
def quadTwoCornerUpper (full0 full1 mid0 mid1 : Jet2) (width : URat) : SInt :=
  let wI := DInterval.ofURat width
  let hI := DInterval.divNat wI 2
  let v0Hi := mid0.v.hi
  let v1Hi := mid1.v.hi
  let v0Pt : DInterval := ⟨v0Hi, v0Hi⟩
  let v1Pt : DInterval := ⟨v1Hi, v1Hi⟩
  let hm := SInt.max v0Hi v1Hi
  let ha0 := (DInterval.sub v0Pt (DInterval.mul hI ⟨mid0.d.lo, mid0.d.lo⟩)).hi
  let ha1 := (DInterval.sub v1Pt (DInterval.mul hI ⟨mid1.d.lo, mid1.d.lo⟩)).hi
  let ha := SInt.max ha0 ha1
  let hb0 := (DInterval.add v0Pt (DInterval.mul hI ⟨mid0.d.hi, mid0.d.hi⟩)).hi
  let hb1 := (DInterval.add v1Pt (DInterval.mul hI ⟨mid1.d.hi, mid1.d.hi⟩)).hi
  let hb := SInt.max hb0 hb1
  let sum4 := SInt.add (SInt.add (SInt.add hm hm) ha) hb
  let trapHi := (DInterval.divNat (DInterval.mul wI ⟨sum4, sum4⟩) 4).hi
  let m2Hi := SInt.maxZero (SInt.max full0.dd.hi full1.dd.hi)
  let curvHi := (DInterval.divNat (DInterval.mul ⟨SInt.zero, m2Hi⟩ (DInterval.pow wI 3)) 24).hi
  let quadHi := SInt.maxZero (SInt.add trapHi curvHi)
  let darbHi := darbouxSupUpper (SInt.max full0.v.hi full1.v.hi) width
  SInt.min darbHi quadHi

/-- Single step `k ↦ k + 1` of `twoCornerQPair` in `Jet2`. -/
def stepTwoCornerPairJet (qR qI xJ yJ gPowJ deltaJ y0Pt : Jet2) : Jet2 × Jet2 :=
  (Jet2.add (Jet2.sub (Jet2.mul qR xJ) (Jet2.mul qI yJ)) (Jet2.mul gPowJ deltaJ),
   Jet2.add (Jet2.add (Jet2.mul qR yJ) (Jet2.mul qI xJ)) (Jet2.mul gPowJ y0Pt))

/-- Carries full-panel and midpoint `(q0, q1, g^k)` 2-jets across `k = 0, 1, ...` for
`SupportLowMode.twoCorner`. -/
structure TwoCornerStepState where
  k : Nat
  q0F : Jet2 × Jet2
  q1F : Jet2 × Jet2
  gPowF : Jet2
  q0M : Jet2 × Jet2
  q1M : Jet2 × Jet2
  gPowM : Jet2

/-- Advances `TwoCornerStepState` by `steps` increments (`k ↦ k + steps`). -/
def advanceTwoCornerState (x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J : Jet2) :
    Nat → TwoCornerStepState → TwoCornerStepState
  | 0, st => st
  | s + 1, st =>
    let st1 : TwoCornerStepState :=
      ⟨Nat.add st.k 1,
       stepTwoCornerPairJet st.q0F.1 st.q0F.2 x0F yF st.gPowF d0F y0J,
       stepTwoCornerPairJet st.q1F.1 st.q1F.2 x1F yF st.gPowF d1F y0J,
       Jet2.mul st.gPowF gF,
       stepTwoCornerPairJet st.q0M.1 st.q0M.2 x0M yM st.gPowM d0M y0J,
       stepTwoCornerPairJet st.q1M.1 st.q1M.2 x1M yM st.gPowM d1M y0J,
       Jet2.mul st.gPowM gM⟩
    advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J s st1

/-- Evaluates `(uLow, uNorm)` across a strictly/weakly increasing list `ns` of indices `2 ≤ n`
using `TwoCornerStepState` when `st.k ≤ n` (and restarting from `k = 0` otherwise). -/
def evalTwoCornerNsAux
    (kFull corrFull u3F x0F x1F yF gF d0F d1F : Jet2)
    (kMid corrMid u3M x0M x1M yM gM d0M d1M y0J : Jet2)
    (width : URat) (wHiMag wSqDiv24HiMag : Nat)
    (st0 : TwoCornerStepState) (st : TwoCornerStepState) :
    List Nat → Option (List (SInt × SInt))
  | [] => some []
  | n :: rest =>
    if Nat.ble 2 n then
      let stN :=
        if Nat.ble st.k n then
          advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J
            (Nat.sub n st.k) st
        else
          advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J n st0
      let argOk :=
        SInt.ble (DInterval.mulNat (Nat.mul 2 (Nat.sub n 2)) yF.v).hi
          (DInterval.mulNat 3 x0F.v).lo
      let x0PowV := DInterval.pow x0F.v n
      let curvOk :=
        SInt.ble (DInterval.mulNat (Nat.sub n 1) stN.gPowF.v).hi
          (DInterval.mulNat (Nat.sub (Nat.mul 2 n) 1) x0PowV).lo
      if argOk && curvOk then
        let rad0F := Jet2.add (Jet2.add (Jet2.sq stN.q0F.1) (Jet2.sq stN.q0F.2)) (Jet2.const reg2m40I)
        let rad1F := Jet2.add (Jet2.add (Jet2.sq stN.q1F.1) (Jet2.sq stN.q1F.2)) (Jet2.const reg2m40I)
        let rad0M := Jet2.add (Jet2.add (Jet2.sq stN.q0M.1) (Jet2.sq stN.q0M.2)) (Jet2.const reg2m40I)
        let rad1M := Jet2.add (Jet2.add (Jet2.sq stN.q1M.1) (Jet2.sq stN.q1M.2)) (Jet2.const reg2m40I)
        match Jet2.sqrtChecked rad0F with
        | none => none
        | some s0F =>
        match Jet2.sqrtChecked rad1F with
        | none => none
        | some s1F =>
        match Jet2.sqrtChecked rad0M with
        | none => none
        | some s0M =>
        match Jet2.sqrtChecked rad1M with
        | none => none
        | some s1M =>
          let f0Full := Jet2.mul kFull (Jet2.mul u3F s0F)
          let f1Full := Jet2.mul kFull (Jet2.mul u3F s1F)
          let f0Mid := Jet2.mul kMid (Jet2.mul u3M s0M)
          let f1Mid := Jet2.mul kMid (Jet2.mul u3M s1M)
          let uLow := quadTwoCornerUpper f0Full f1Full f0Mid f1Mid width
          let mNorm := DInterval.mul corrMid.v stN.gPowM.v
          let uNorm := quadMulUpper corrFull stN.gPowF mNorm wHiMag wSqDiv24HiMag
          match evalTwoCornerNsAux kFull corrFull u3F x0F x1F yF gF d0F d1F
              kMid corrMid u3M x0M x1M yM gM d0M d1M y0J
              width wHiMag wSqDiv24HiMag st0 stN rest with
          | none => none
          | some tail => some ((uLow, uNorm) :: tail)
      else none
    else none

/-- Evaluates `(min uGeom uTri, uNorm)` across `ns` for `SupportLowMode.geom`. -/
def evalGeomNsAux (mFull gFull kFull kErrFull corrFull : Jet2)
    (mMid gMid kMid kErrMid corrMid : Jet2)
    (wHiMag wSqDiv24HiMag : Nat) (curN : Nat) (gpF : GeomPowJet) (gpM : GeomPowJet) :
    List Nat → List (SInt × SInt)
  | [] => []
  | n :: rest =>
    let (gpF', gpM') :=
      if Nat.beq n curN then (gpF, gpM)
      else if Nat.beq n (Nat.add curN 1) then
        (GeomPowJet.step mFull gFull gpF, GeomPowJet.step mMid gMid gpM)
      else
        (geomPowJet mFull gFull n, geomPowJet mMid gMid n)
    let mGeom := DInterval.mul kErrMid.v gpM'.s.v
    let mTri := DInterval.mul kMid.v (DInterval.add gpM'.mPow.v gpM'.gPow.v)
    let mNorm := DInterval.mul corrMid.v gpM'.gPow.v
    let uGeom := quadMulUpper kErrFull gpF'.s mGeom wHiMag wSqDiv24HiMag
    let uTri := quadMulUpper kFull (Jet2.add gpF'.mPow gpF'.gPow) mTri wHiMag wSqDiv24HiMag
    let uNorm := quadMulUpper corrFull gpF'.gPow mNorm wHiMag wSqDiv24HiMag
    (SInt.min uGeom uTri, uNorm) ::
      evalGeomNsAux mFull gFull kFull kErrFull corrFull
        mMid gMid kMid kErrMid corrMid wHiMag wSqDiv24HiMag n gpF' gpM' rest

/-- Evaluates a single `SupportLowPanelSpec` across all `n ∈ ns`. -/
def evalSupportLowPanel (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt y0Pt a0I : DInterval) (spec : SupportLowPanelSpec) :
    Option (List (SInt × SInt)) :=
  let a := spec.tL
  let b := spec.tR
  if spec.valid && a.pos && b.valid && rhoLo.valid && rhoHi.valid && R.valid && c.pos &&
      URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
      URat.ltVal a b && URat.ltVal b ⟨1, 1⟩ then
    let mw := midpointAndWidth a b
    let mid := mw.1
    let width := mw.2
    let useRatCorr := URat.leVal b ⟨19, 50⟩
    let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
    let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
    match spec.mode with
    | .darboux =>
      match Jet2.sharpKernelModeChecked a b .exact with
      | none => none
      | some kFull =>
      match Jet2.sharpNormalCorrChecked useRatCorr a b with
      | none => none
      | some corrFull =>
      match DInterval.expNegFourChecked
          (DInterval.divNat (DInterval.sq (Jet2.scaleVar a b c).v) 2) with
      | none => none
      | some gI =>
        some (evalLowDarbouxForNs kFull.v corrFull.v gI width ns)
    | .geom modMode kerMode reLo reHi errSq =>
      match ns with
      | [] => some []
      | n0 :: _ =>
        let uF := Jet2.scaleVar a b c
        let uM := Jet2.scaleVar mid mid c
        match evalSupportModulusJet true a b rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode with
        | none => none
        | some mF =>
        match evalSupportModulusJet false mid mid rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode with
        | none => none
        | some mM =>
        match Jet2.sharpKernelModeChecked a b kerMode with
        | none => none
        | some kF =>
        match Jet2.sharpKernelModeChecked mid mid kerMode with
        | none => none
        | some kM =>
        match Jet2.sharpNormalCorrChecked useRatCorr a b with
        | none => none
        | some cF =>
        match Jet2.sharpNormalCorrChecked useRatCorr mid mid with
        | none => none
        | some cM =>
        match Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq uF) 2) with
        | none => none
        | some gF =>
        match Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq uM) 2) with
        | none => none
        | some gM =>
        match Jet2.quadSubExpDivCubeChecked a b c with
        | none => none
        | some qseF =>
        match Jet2.quadSubExpDivCubeChecked mid mid c with
        | none => none
        | some qseM =>
        match evalDeltaLoJet a b c rhoLo R uF qseF reLo with
        | none => none
        | some d0F =>
        match evalDeltaHiJet a b c rhoHi m4Pt uF qseF reHi with
        | none => none
        | some d1F =>
        match evalDeltaLoJet mid mid c rhoLo R uM qseM reLo with
        | none => none
        | some d0M =>
        match evalDeltaHiJet mid mid c rhoHi m4Pt uM qseM reHi with
        | none => none
        | some d1M =>
        match evalSqChoiceChecked d0F d1F (DInterval.add d0F.v d1F.v) errSq with
        | none => none
        | some dSqF =>
          let dSqM := evalSqChoiceUnchecked d0M d1M errSq
          let radF := Jet2.add (Jet2.add dSqF (Jet2.const jsqPt)) (Jet2.const reg2m40I)
          let radM := Jet2.add (Jet2.add dSqM (Jet2.const jsqPt)) (Jet2.const reg2m40I)
          match Jet2.sqrtChecked radF with
          | none => none
          | some sqF =>
          match Jet2.sqrtChecked radM with
          | none => none
          | some sqM =>
            let errF := Jet2.mul (Jet2.pow uF 3) sqF
            let errM := Jet2.mul (Jet2.pow uM 3) sqM
            let kErrF := Jet2.mul kF errF
            let kErrM := Jet2.mul kM errM
            let gpF0 := geomPowJet mF gF n0
            let gpM0 := geomPowJet mM gM n0
            some (evalGeomNsAux mF gF kF kErrF cF mM gM kM kErrM cM
              wHiMag wSqDiv24HiMag n0 gpF0 gpM0 ns)
    | .twoCorner kerMode reLo reHi =>
      let uF := Jet2.scaleVar a b c
      let uM := Jet2.scaleVar mid mid c
      match Jet2.sharpKernelModeChecked a b kerMode with
      | none => none
      | some kF =>
      match Jet2.sharpKernelModeChecked mid mid kerMode with
      | none => none
      | some kM =>
      match Jet2.sharpNormalCorrChecked useRatCorr a b with
      | none => none
      | some cF =>
      match Jet2.sharpNormalCorrChecked useRatCorr mid mid with
      | none => none
      | some cM =>
      match Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq uF) 2) with
      | none => none
      | some gF =>
      match Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq uM) 2) with
      | none => none
      | some gM =>
      match Jet2.quadSubExpDivCubeChecked a b c with
      | none => none
      | some qseF =>
      match Jet2.quadSubExpDivCubeChecked mid mid c with
      | none => none
      | some qseM =>
      match evalDeltaLoJet a b c rhoLo R uF qseF reLo with
      | none => none
      | some d0F =>
      match evalDeltaHiJet a b c rhoHi m4Pt uF qseF reHi with
      | none => none
      | some d1F =>
      match evalDeltaLoJet mid mid c rhoLo R uM qseM reLo with
      | none => none
      | some d0M =>
      match evalDeltaHiJet mid mid c rhoHi m4Pt uM qseM reHi with
      | none => none
      | some d1M =>
        let u3F := Jet2.pow uF 3
        let u3M := Jet2.pow uM 3
        let x0F := Jet2.add gF (Jet2.mul u3F d0F)
        let x1F := Jet2.add gF (Jet2.mul u3F d1F)
        let x0M := Jet2.add gM (Jet2.mul u3M d0M)
        let x1M := Jet2.add gM (Jet2.mul u3M d1M)
        if x0F.v.posGuard then
          let y0J := Jet2.const y0Pt
          let yF := Jet2.mul u3F y0J
          let yM := Jet2.mul u3M y0J
          let zeroJ := Jet2.const DInterval.zero
          let oneJ := Jet2.const (DInterval.ofNat 1)
          let st0 : TwoCornerStepState :=
            ⟨0, (zeroJ, zeroJ), (zeroJ, zeroJ), oneJ, (zeroJ, zeroJ), (zeroJ, zeroJ), oneJ⟩
          evalTwoCornerNsAux kF cF u3F x0F x1F yF gF d0F d1F
            kM cM u3M x0M x1M yM gM d0M d1M y0J width wHiMag wSqDiv24HiMag st0 st0 ns
        else none
  else none

/-- Smooth high-panel quadrature loop over `ns`. -/
def evalSupportHighSmoothForNs (mFull kFull mMid kMid : Jet2)
    (wHiMag wSqDiv24HiMag : Nat) : List Nat → List SInt
  | [] => []
  | n :: rest =>
    let mPowF := Jet2.pow mFull n
    let mV := DInterval.mul kMid.v (DInterval.pow mMid.v n)
    quadMulUpper kFull mPowF mV wHiMag wSqDiv24HiMag ::
      evalSupportHighSmoothForNs mFull kFull mMid kMid wHiMag wSqDiv24HiMag rest

/-- Evaluates a single `SupportHighPanelSpec` across all `n ∈ ns`. -/
def evalSupportHighPanel (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (spec : SupportHighPanelSpec) :
    Option (List SInt) :=
  let a := spec.tL
  let b := spec.tR
  if spec.valid && a.pos && b.valid && rhoLo.valid && rhoHi.valid && R.valid && c.valid &&
      URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
      URat.ltVal a b && URat.ltVal b ⟨1, 1⟩ then
    let mw := midpointAndWidth a b
    let mid := mw.1
    let width := mw.2
    match spec.smooth with
    | some (modMode, kerMode) =>
      match evalSupportModulusJet true a b rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode with
      | none => none
      | some mF =>
      match evalSupportModulusJet false mid mid rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode with
      | none => none
      | some mM =>
      match Jet2.sharpKernelModeChecked a b kerMode with
      | none => none
      | some kF =>
      match Jet2.sharpKernelModeChecked mid mid kerMode with
      | none => none
      | some kM =>
        let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
        let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
        some (evalSupportHighSmoothForNs mF kF mM kM wHiMag wSqDiv24HiMag ns)
    | none =>
      match Jet2.sharpKernelModeChecked a b .exact with
      | none => none
      | some kFull =>
        let uHigh := darbouxSupUpper kFull.v.hi width
        some (ns.map fun _ => uHigh)
  else none

/-- Named leaf evaluator for low-frequency panels. -/
def supportLowLeaf (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt y0Pt a0I : DInterval) (p : SupportLowPanelSpec) :
    Option (PanelSeg (List (SInt × SInt))) :=
  match evalSupportLowPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I p with
  | none => none
  | some v => some ⟨p.tL, p.tR, v⟩

/-- Named leaf evaluator for high-frequency panels. -/
def supportHighLeaf (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (p : SupportHighPanelSpec) :
    Option (PanelSeg (List SInt)) :=
  match evalSupportHighPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I p with
  | none => none
  | some v => some ⟨p.tL, p.tR, v⟩

/-- Contiguous segment-tree reduction of `lowPanels` over `[eps, tau]`. -/
def checkSupportLowPanels (ns : List Nat) (rhoLo rhoHi R c eps tau : URat)
    (dPt m4Pt jsqPt y0Pt a0I : DInterval) (panels : List SupportLowPanelSpec) :
    Option (List (SInt × SInt)) :=
  reduceContiguousSegments (supportLowLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I)
    addLowVec eps tau panels

/-- Contiguous segment-tree reduction of `highPanels` over `[tau, finish]`. -/
def checkSupportHighPanels (ns : List Nat) (rhoLo rhoHi R c tau finish : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (panels : List SupportHighPanelSpec) :
    Option (List SInt) :=
  reduceContiguousSegments (supportHighLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I)
    addHighVec tau finish panels

/-- 16-panel chunk reducer for `lowPanels`. -/
def evalSupportLowChunk16 (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt y0Pt a0I : DInterval) (k : Nat) (panels : List SupportLowPanelSpec) :
    List (Option (PanelSeg (List (SInt × SInt)))) :=
  pairReduce4 (combPanelSeg addLowVec)
    (mapLeafOption (supportLowLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I)
      (takePanels 16 (iterDrop16 k panels)))

/-- 16-panel chunk reducer for `highPanels`. -/
def evalSupportHighChunk16 (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (k : Nat) (panels : List SupportHighPanelSpec) :
    List (Option (PanelSeg (List SInt))) :=
  pairReduce4 (combPanelSeg addHighVec)
    (mapLeafOption (supportHighLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I)
      (takePanels 16 (iterDrop16 k panels)))

/-- Pure `Nat` cross-multiplied certificate for `surrogateB r ≤ bHi` (`2 ≤ bHi^2 + r * bHi`). -/
def checkSurrogateBHiQuad (r bHi : URat) : Bool :=
  r.valid && bHi.valid &&
    Nat.ble
      (Nat.mul (Nat.mul 2 (Nat.mul bHi.den bHi.den)) r.den)
      (Nat.add (Nat.mul (Nat.mul bHi.num bHi.num) r.den)
        (Nat.mul (Nat.mul r.num bHi.num) bHi.den))

/-- Strip-wide `D = ρ + η` upper bound `dStripHi` from either `R^2 ≤ rhoLo^2 + 8` or
the square-root lower witness `sRhoLo^2 ≤ rhoLo^2 + 8` (`sRhoLo ≤ R`). -/
def computeStripDBaseHi (rhoLo rhoHi R bRhoHiHi bRhoLoHi sRhoLo : URat) : Option SInt :=
  if rhoLo.valid && rhoHi.valid && R.pos &&
      URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi then
    let rSqLhs := Nat.mul (Nat.mul R.num R.num) (Nat.mul rhoLo.den rhoLo.den)
    let rSqRhs :=
      Nat.mul (Nat.mul R.den R.den)
        (Nat.add (Nat.mul rhoLo.num rhoLo.num)
          (Nat.mul 8 (Nat.mul rhoLo.den rhoLo.den)))
    if Nat.ble rSqLhs rSqRhs then
      if checkSurrogateBHiQuad rhoHi bRhoHiHi then
        let dI := DInterval.add (DInterval.ofURat rhoHi) (DInterval.ofURat bRhoHiHi)
        dI.hi.letForce fun hi => some hi
      else none
    else
      if sRhoLo.valid && checkSurrogateBHiQuad rhoLo bRhoLoHi && URat.leVal sRhoLo R then
        let sSqLhs := Nat.mul (Nat.mul sRhoLo.num sRhoLo.num) (Nat.mul rhoLo.den rhoLo.den)
        let sSqRhs :=
          Nat.mul (Nat.mul sRhoLo.den sRhoLo.den)
            (Nat.add (Nat.mul rhoLo.num rhoLo.num)
              (Nat.mul 8 (Nat.mul rhoLo.den rhoLo.den)))
        if Nat.ble sSqLhs sSqRhs then
          let rRadI := DInterval.ofURat R
          let fourR := DInterval.mulNat 4 rRadI
          if fourR.posGuard then
            let diffSq := DInterval.sq (DInterval.sub rRadI (DInterval.ofURat sRhoLo))
            let corr := DInterval.divPos diffSq fourR
            let dI := DInterval.add
              (DInterval.add (DInterval.ofURat rhoHi) (DInterval.ofURat bRhoLoHi)) corr
            dI.hi.letForce fun hi => some hi
          else none
        else none
      else none
  else none

/-- Lower `surrogateZeta` grid bound on a `(h, |β|)` subcell. -/
def subcellZLo (rhoHi bRhoHiLo hLo hHi betaHi : URat) : SInt :=
  let rI := DInterval.ofURat rhoHi
  let hHiI := DInterval.ofURat hHi
  let z1 := (DInterval.ofURat hLo).lo
  let z2 := (DInterval.sub (DInterval.divPos (DInterval.ofNat 2) hHiI) rI).lo
  let z3 := (DInterval.ofURat bRhoHiLo).lo
  let z4 := (DInterval.divPos
    (DInterval.sub (DInterval.ofNat 1) (DInterval.sq (DInterval.ofURat betaHi))) hHiI).lo
  SInt.min rI.lo (SInt.maxZero (SInt.max (SInt.max z1 z2) (SInt.max z3 z4)))

/-- Upper `prawitzCellJsquare` grid bound on a `(h, |β|)` subcell. -/
def subcellJsqHi (rhoHi : URat) (zLo : SInt) : SInt :=
  let rI := DInterval.ofURat rhoHi
  let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
  let c1 := DInterval.mul (DInterval.ofURat rSub1) (DInterval.add rI (DInterval.ofURat ⟨5, 3⟩))
  let c2 := DInterval.sub (DInterval.sq rI) (DInterval.sq ⟨zLo, zLo⟩)
  (DInterval.divNat ⟨SInt.zero, SInt.maxZero (SInt.min c1.hi c2.hi)⟩ 36).hi

/-- Upper `D = ρ + η` grid bound on a `(h, |β|)` subcell. -/
def subcellDHi (rhoLo rhoHi R hLo hHi : URat) (zLo dStripHi : SInt) : SInt :=
  let rI := DInterval.ofURat rhoHi
  let hHiI := DInterval.ofURat hHi
  let dTrivHi := (DInterval.add rI hHiI).hi
  let excessI := DInterval.divPos
    (DInterval.sub
      (DInterval.mul (DInterval.ofURat hLo) (DInterval.add (DInterval.ofURat rhoLo) ⟨zLo, zLo⟩))
      (DInterval.ofNat 2))
    (DInterval.ofURat R)
  let dSameHi := (DInterval.sub (DInterval.add rI hHiI) excessI).hi
  SInt.max (DInterval.ofNat 1).lo (SInt.min dTrivHi (SInt.min dStripHi dSameHi))

/-- Coarse fourth-moment interval `R * rhoHi`. -/
def subcellM4CoarseI (rhoHi R : URat) : DInterval :=
  DInterval.mul (DInterval.ofURat R) (DInterval.ofURat rhoHi)

/-- Radial fourth-moment interval `1 + ((R + 1)^2 / (R + 1/2)) * (rhoHi - 1)`. -/
def subcellM4RadI (rhoHi R : URat) : DInterval :=
  let rRadI := DInterval.ofURat R
  let rPlusHalfI := DInterval.add rRadI (DInterval.ofURat ⟨1, 2⟩)
  let rSub1 : URat := ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩
  DInterval.add (DInterval.ofNat 1)
    (DInterval.mul
      (DInterval.divPos (DInterval.sq (DInterval.add rRadI (DInterval.ofNat 1))) rPlusHalfI)
      (DInterval.ofURat rSub1))

/-- Linear-witness signwise Hankel fourth-moment interval on a `(h, |β|)` subcell. -/
def subcellM4HankelI (rhoHi R hHi : URat) (sc : SupportSubcellSpec) : DInterval :=
  let rI := DInterval.ofURat rhoHi
  let rRadI := DInterval.ofURat R
  let mHiI := DInterval.divNat (DInterval.ofURat hHi) 2
  let apLoI := DInterval.divNat
    (DInterval.add (DInterval.ofNat 1) (DInterval.ofURat sc.betaLo)) 2
  let amRaw := DInterval.divNat
    (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat sc.betaHi)) 2
  let amLoI : DInterval := ⟨SInt.maxZero amRaw.lo, SInt.maxZero amRaw.hi⟩
  let bpHiI := DInterval.sub rI (DInterval.divPos (DInterval.sq amLoI) mHiI)
  let sI := DInterval.ofURat sc.sWit
  let tI := DInterval.ofURat sc.tWit
  let sSubTURat : URat :=
    ⟨Nat.sub (Nat.mul sc.sWit.num sc.tWit.den) (Nat.mul sc.tWit.num sc.sWit.den),
     Nat.mul sc.sWit.den sc.tWit.den⟩
  let sSubTI := DInterval.ofURat sSubTURat
  DInterval.add
    (DInterval.add
      (DInterval.sub
        (DInterval.sub (DInterval.mul rRadI rI)
          (DInterval.mulNat 2 (DInterval.mul tI (DInterval.sub rRadI rI))))
        (DInterval.mulNat 2
          (DInterval.mul sSubTI (DInterval.sub (DInterval.mul rRadI apLoI) bpHiI))))
      (DInterval.mul (DInterval.sq sI) (DInterval.sub (DInterval.mul rRadI mHiI) apLoI)))
    (DInterval.mul (DInterval.sq tI) (DInterval.sub (DInterval.mul rRadI mHiI) amLoI))

/-- Clamped minimum of three `DInterval` upper endpoints. -/
def combineM4Intervals (I1 I2 I3 : DInterval) : SInt :=
  SInt.maxZero (SInt.min (SInt.min I1.hi I2.hi) I3.hi)

/-- Upper `fourthMoment` grid bound (min of coarse, radial, and linear-witness signwise Hankel). -/
def subcellM4Hi (rhoHi R hHi : URat) (sc : SupportSubcellSpec) : SInt :=
  combineM4Intervals (subcellM4CoarseI rhoHi R) (subcellM4RadI rhoHi R)
    (subcellM4HankelI rhoHi R hHi sc)

/-- Packs `(dHi, m4Hi, jsqHi, y0I.hi)` into forced point `DInterval`s once `y0I` is computed. -/
def finishSubcellPts (dHi m4Hi jsqHi : SInt) :
    Option DInterval → Option (DInterval × DInterval × DInterval × DInterval)
  | none => none
  | some y0I =>
    (⟨dHi, dHi⟩ : DInterval).letForce fun dP =>
      (⟨m4Hi, m4Hi⟩ : DInterval).letForce fun mP =>
        (⟨jsqHi, jsqHi⟩ : DInterval).letForce fun jP =>
          (⟨y0I.hi, y0I.hi⟩ : DInterval).letForce fun yP => some (dP, mP, jP, yP)

/-- Computes certified subcell point bounds `(dPt, m4Pt, jsqPt, y0Pt)` on `(h, |β|)`. -/
def computeSubcellBounds (rhoLo rhoHi R bRhoHiLo : URat) (dStripHi : SInt)
    (hLo hHi : URat) (sc : SupportSubcellSpec) :
    Option (DInterval × DInterval × DInterval × DInterval) :=
  if rhoLo.valid && rhoHi.valid && R.pos && bRhoHiLo.valid &&
      URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
      checkBetaHiLoQuad rhoHi bRhoHiLo &&
      hLo.pos && hHi.valid && URat.leVal hLo hHi && URat.leVal hHi ⟨1, 1⟩ &&
      sc.betaLo.valid && sc.betaHi.valid &&
      URat.leVal sc.betaLo sc.betaHi && URat.leVal sc.betaHi ⟨1, 1⟩ &&
      sc.sWit.valid && sc.tWit.valid && URat.leVal sc.tWit sc.sWit &&
      (DInterval.ofURat hHi).posGuard && (DInterval.ofURat R).posGuard &&
      (DInterval.divNat (DInterval.ofURat hHi) 2).posGuard &&
      (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)).posGuard then
    let zLo := subcellZLo rhoHi bRhoHiLo hLo hHi sc.betaHi
    let jsqHi := subcellJsqHi rhoHi zLo
    let dHi := subcellDHi rhoLo rhoHi R hLo hHi zLo dStripHi
    let m4Hi := subcellM4Hi rhoHi R hHi sc
    finishSubcellPts dHi m4Hi jsqHi (DInterval.sqrtChecked ⟨jsqHi, jsqHi⟩)
  else none

/-- Checks the 7-term endpoint-split total against `target` across all `n ∈ ns`
using `sharpenedTail4UpperChecked`. -/
def checkSupportTotalsForNs (rhoLo rhoHi c tau eps target : URat) (endN endH : SInt) :
    List Nat → List (SInt × SInt) → List SInt → Bool
  | [], [], [] => true
  | n :: nsRest, lowPair :: lowRest, highSum :: highRest =>
      (match endpointLUpperChecked n rhoHi c eps,
          sharpenedTail4UpperChecked n c tau with
      | some endL, some tailHi =>
          let baseS :=
            SInt.add
              (SInt.add
                (SInt.add
                  (SInt.add (SInt.add lowPair.1 endL) lowPair.2)
                  endN)
                highSum)
              endH
          (SInt.add baseS tailHi).letForce fun totalHi =>
            checkScoreSqLt n totalHi rhoLo target
      | _, _ => false) &&
        checkSupportTotalsForNs rhoLo rhoHi c tau eps target endN endH
          nsRest lowRest highRest
  | _, _, _ => false

/-- Complete executable verifier for a single `SupportSubcellSpec` across all `n ∈ ns`. -/
def checkSupportSubcellSpec (ns : List Nat) (rhoLo rhoHi R bRhoHiLo eps target : URat)
    (dStripHi : SInt) (hLo hHi : URat) (sc : SupportSubcellSpec) : Bool :=
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    rhoLo.pos && rhoHi.valid && R.pos && bRhoHiLo.valid && eps.pos && target.pos &&
    URat.ltVal eps ⟨1, 1⟩ &&
    URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
    checkBetaHiLoQuad rhoHi bRhoHiLo &&
    sc.c.pos && sc.tau.pos && URat.ltVal sc.tau ⟨1, 1⟩ && URat.leVal eps sc.tau &&
    allBoolList SupportLowPanelSpec.valid sc.lowPanels &&
    allBoolList SupportHighPanelSpec.valid sc.highPanels &&
    (let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
     URat.leVal sc.tau oneSubEps &&
       match computeSubcellBounds rhoLo rhoHi R bRhoHiLo dStripHi hLo hHi sc with
       | none => false
       | some (dPt, m4Pt, jsqPt, y0Pt) =>
       match DInterval.profileA0Checked with
       | none => false
       | some a0I =>
       match endpointNUpperChecked eps with
       | none => false
       | some endN =>
       match endpointHUpperChecked eps with
       | none => false
       | some endH =>
       match checkSupportLowPanels ns rhoLo rhoHi R sc.c eps sc.tau
           dPt m4Pt jsqPt y0Pt a0I sc.lowPanels with
       | none => false
       | some lowTotals =>
       match checkSupportHighPanels ns rhoLo rhoHi R sc.c sc.tau oneSubEps
           dPt m4Pt jsqPt a0I sc.highPanels with
       | none => false
       | some highTotals =>
           checkSupportTotalsForNs rhoLo rhoHi sc.c sc.tau eps target
             endN endH ns lowTotals highTotals)

/-- Chunked finish helper for `checkSupportSubcellSpec_of_chunks`. -/
def checkSupportSubcellHeaderAndFinish
    (ns : List Nat) (rhoLo rhoHi R bRhoHiLo eps target : URat)
    (hLo hHi : URat) (sc : SupportSubcellSpec) (endN endH : SInt)
    (lowChunks : List (Option (PanelSeg (List (SInt × SInt)))))
    (highChunks : List (Option (PanelSeg (List SInt)))) : Bool :=
  let _ := hLo
  let _ := hHi
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    rhoLo.pos && rhoHi.valid && R.pos && bRhoHiLo.valid && eps.pos && target.pos &&
    URat.ltVal eps ⟨1, 1⟩ &&
    URat.leVal ⟨1, 1⟩ rhoLo && URat.leVal rhoLo rhoHi &&
    checkBetaHiLoQuad rhoHi bRhoHiLo &&
    sc.c.pos && sc.tau.pos && URat.ltVal sc.tau ⟨1, 1⟩ && URat.leVal eps sc.tau &&
    allBoolList SupportLowPanelSpec.valid sc.lowPanels &&
    allBoolList SupportHighPanelSpec.valid sc.highPanels &&
    (let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
     URat.leVal sc.tau oneSubEps &&
       match finishPanelChunks addLowVec eps sc.tau lowChunks with
       | none => false
       | some lowTotals =>
       match finishPanelChunks addHighVec sc.tau oneSubEps highChunks with
       | none => false
       | some highTotals =>
           checkSupportTotalsForNs rhoLo rhoHi sc.c sc.tau eps target
             endN endH ns lowTotals highTotals)

/-- Pure `Nat` check that `betaEnd` covers all feasible `|signedSecondMoment P|` on
`h ∈ [hLo, hHi]` and `ρ ≤ rhoHi`: either `1 ≤ hLo^2 + betaEnd^2` or
`rhoHi * hHi ≤ 1 + betaEnd^2`. -/
def checkBetaEndFeasible (rhoHi hLo hHi betaEnd : URat) : Bool :=
  let hLoDen2 := Nat.mul hLo.den hLo.den
  let bDen2 := Nat.mul betaEnd.den betaEnd.den
  let hLoNum2 := Nat.mul hLo.num hLo.num
  let bNum2 := Nat.mul betaEnd.num betaEnd.num
  let circleOk :=
    Nat.ble (Nat.mul hLoDen2 bDen2)
      (Nat.add (Nat.mul hLoNum2 bDen2) (Nat.mul bNum2 hLoDen2))
  let momentOk :=
    Nat.ble (Nat.mul (Nat.mul rhoHi.num hHi.num) bDen2)
      (Nat.mul (Nat.mul rhoHi.den hHi.den) (Nat.add bDen2 bNum2))
  circleOk || momentOk

/-- Header check for an `h`-slice `grp : SupportHGroupSpec` (`[hLo, hHi]`), verifying that
`grp.subcells` is nonempty, starts at `0`, forms a contiguous `|β|` chain, and ends at a
feasible ceiling `betaEnd ≤ 1`. -/
def checkSupportHGroupHeader (rhoHi : URat) (grp : SupportHGroupSpec) : Bool :=
  rhoHi.valid && grp.hLo.pos && grp.hHi.valid &&
    URat.leVal grp.hLo grp.hHi && URat.leVal grp.hHi ⟨1, 1⟩ &&
    match grp.subcells with
    | [] => false
    | head :: tail =>
      let betaEnd := ((head :: tail).getLast (List.cons_ne_nil head tail)).betaHi
      betaEnd.valid && URat.leVal betaEnd ⟨1, 1⟩ &&
        checkBetaEndFeasible rhoHi grp.hLo grp.hHi betaEnd &&
        checkContiguousURatCover SupportSubcellSpec.betaLo SupportSubcellSpec.betaHi
          ⟨0, 1⟩ betaEnd (head :: tail)

/-- Complete executable verifier for an `h`-slice `SupportHGroupSpec`. -/
def checkSupportHGroupSpec (ns : List Nat) (rhoLo rhoHi R bRhoHiLo eps target : URat)
    (dStripHi : SInt) (grp : SupportHGroupSpec) : Bool :=
  checkSupportHGroupHeader rhoHi grp &&
    allBoolList
      (checkSupportSubcellSpec ns rhoLo rhoHi R bRhoHiLo eps target dStripHi grp.hLo grp.hHi)
      grp.subcells

/-- Strip header check (verifying `1 ≤ rhoLo ≤ rhoHi`, `bRhoHiLo ≤ surrogateB rhoHi`,
`computeStripDBaseHi = some _`, and contiguous `h`-slice coverage of `[hStart, 1]` with
`hStart * rhoHi ≤ 1`). -/
def checkSupportStripHeader (ns : List Nat) (eps target : URat)
    (strip : SupportStripSpec) : Bool :=
  !ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) ns &&
    eps.pos && target.pos && URat.ltVal eps ⟨1, 1⟩ &&
    strip.rhoLo.pos && strip.rhoHi.valid && strip.R.pos && strip.bRhoHiLo.valid &&
    URat.leVal ⟨1, 1⟩ strip.rhoLo && URat.leVal strip.rhoLo strip.rhoHi &&
    checkBetaHiLoQuad strip.rhoHi strip.bRhoHiLo &&
    match computeStripDBaseHi strip.rhoLo strip.rhoHi strip.R
        strip.bRhoHiHi strip.bRhoLoHi strip.sRhoLo,
        strip.hGroups with
    | some _, head :: tail =>
      head.hLo.pos &&
        Nat.ble (Nat.mul head.hLo.num strip.rhoHi.num)
          (Nat.mul head.hLo.den strip.rhoHi.den) &&
        checkContiguousURatCover SupportHGroupSpec.hLo SupportHGroupSpec.hHi
          head.hLo ⟨1, 1⟩ (head :: tail)
    | _, _ => false

/-- Complete executable verifier for a closed `ρ`-strip (`SupportStripSpec`). -/
def checkSupportStripSpec (ns : List Nat) (eps target : URat)
    (strip : SupportStripSpec) : Bool :=
  checkSupportStripHeader ns eps target strip &&
    match computeStripDBaseHi strip.rhoLo strip.rhoHi strip.R
        strip.bRhoHiHi strip.bRhoLoHi strip.sRhoLo with
    | none => false
    | some dStripHi =>
      allBoolList
        (checkSupportHGroupSpec ns strip.rhoLo strip.rhoHi strip.R strip.bRhoHiLo
          eps target dStripHi)
        strip.hGroups

/-- Cover header check for `SupportCoverSpec`. -/
def checkSupportCoverHeader (cover : SupportCoverSpec) : Bool :=
  !cover.ns.isEmpty && allBoolList (fun n => Nat.ble 1 n) cover.ns &&
    cover.rhoStart.valid && cover.rhoEnd.valid &&
    cover.eps.pos && cover.target.pos &&
    URat.leVal ⟨1, 1⟩ cover.rhoStart && URat.leVal cover.rhoStart cover.rhoEnd &&
    checkContiguousURatCover SupportStripSpec.rhoLo SupportStripSpec.rhoHi
      cover.rhoStart cover.rhoEnd cover.strips

/-- Complete executable verifier for a multi-strip bounded-support cover (`SupportCoverSpec`). -/
def checkSupportCoverSpec (cover : SupportCoverSpec) : Bool :=
  checkSupportCoverHeader cover &&
    allBoolList (checkSupportStripSpec cover.ns cover.eps cover.target) cover.strips

/-! ## 2. Real Soundness Proofs -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

private theorem opt_ite_some {α : Type*} {cond : Bool} {v out : α}
    (h : (if cond then some v else none) = some out) : cond = true ∧ v = out := by
  cases cond
  · simp at h
  · simpa using h

private theorem opt_ite_bind_some {α : Type*} {cond : Bool} {opt : Option α} {out : α}
    (h : (if cond then opt else none) = some out) : cond = true ∧ opt = some out := by
  cases cond
  · simp at h
  · simpa using h

local macro "unopt " x:ident " : " hx:ident " ← " e:term " in " tgt:ident : tactic =>
  `(tactic| (
    rcases $hx:ident : $e with _ | $x:ident
    { rw [$hx:ident] at $tgt:ident; cases $tgt:ident }
    rw [$hx:ident] at $tgt:ident
    dsimp (config := { zeta := false, proj := false }) only at $tgt:ident))

local macro "unopt_bool " x:ident " : " hx:ident " ← " e:term " in " tgt:ident : tactic =>
  `(tactic| (
    rcases $hx:ident : $e with _ | $x:ident
    { rw [$hx:ident] at $tgt:ident; cases $tgt:ident }
    rw [$hx:ident] at $tgt:ident
    dsimp (config := { zeta := false, proj := false }) only at $tgt:ident))

private theorem allBoolList_iff_forall {α : Type} (p : α → Bool) (xs : List α) :
    allBoolList p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [allBoolList]
  | cons a rest ih =>
    simp only [allBoolList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

private theorem reg2m40I_mem : reg2m40I.mem ((1 : ℝ) / 1099511627776) := by
  unfold reg2m40I DInterval.mem SInt.toReal SInt.toInt
  rw [prawitzGridScale_eq]
  norm_num

/-! ### 2.1 Modular Chunk / Subcell / Strip / Cover Assembly Theorems -/

private theorem take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), takePanels n xs ++ dropPanels n xs = xs
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, x :: rest => by
      simp only [takePanels, dropPanels, List.cons_append, take_append_drop n rest]

private theorem mapLeaf_take {α β : Type} (f : α → Option β) :
    ∀ (n : Nat) (xs : List α),
      mapLeafOption f (takePanels n xs) = takePanels n (mapLeafOption f xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, _ :: rest => by
      simp only [takePanels, mapLeafOption, mapLeaf_take f n rest]

private theorem mapLeaf_drop {α β : Type} (f : α → Option β) :
    ∀ (n : Nat) (xs : List α),
      mapLeafOption f (dropPanels n xs) = dropPanels n (mapLeafOption f xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ n, _ :: rest => by
      simp only [dropPanels, mapLeafOption, mapLeaf_drop f n rest]

private theorem take_pairReduce {α : Type} (comb : α → α → Option α) :
    ∀ (k : Nat) (xs : List (Option α)),
      takePanels k (pairReduceAux comb none xs) =
        pairReduceAux comb none (takePanels (Nat.mul 2 k) xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ k, [_] => by cases k <;> rfl
  | Nat.succ k, ox :: oy :: rest => by
      change (let r := match ox, oy with
        | some vx, some vy => comb vx vy
        | _, _ => none
        r :: takePanels k (pairReduceAux comb none rest)) =
        (let r := match ox, oy with
        | some vx, some vy => comb vx vy
        | _, _ => none
        r :: pairReduceAux comb none (takePanels (Nat.mul 2 k) rest))
      rw [take_pairReduce comb k rest]

private theorem drop_pairReduce {α : Type} (comb : α → α → Option α) :
    ∀ (k : Nat) (xs : List (Option α)),
      dropPanels k (pairReduceAux comb none xs) =
        pairReduceAux comb none (dropPanels (Nat.mul 2 k) xs)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ k, [_] => by cases k <;> rfl
  | Nat.succ k, _ :: _ :: rest => by
      change dropPanels k (pairReduceAux comb none rest) =
        pairReduceAux comb none (dropPanels (Nat.mul 2 k) rest)
      rw [drop_pairReduce comb k rest]

private theorem pairReduce4_split {α β : Type} (comb : β → β → Option β)
    (f : α → Option β) (xs : List α) :
    pairReduce4 comb (mapLeafOption f xs) =
      pairReduce4 comb (mapLeafOption f (takePanels 16 xs)) ++
        pairReduce4 comb (mapLeafOption f (dropPanels 16 xs)) := by
  have hsplit := (take_append_drop 1 (pairReduce4 comb (mapLeafOption f xs))).symm
  have htake :
      takePanels 1 (pairReduce4 comb (mapLeafOption f xs)) =
        pairReduce4 comb (mapLeafOption f (takePanels 16 xs)) := by
    unfold pairReduce4
    rw [take_pairReduce, take_pairReduce, take_pairReduce, take_pairReduce, ← mapLeaf_take]
  have hdrop :
      dropPanels 1 (pairReduce4 comb (mapLeafOption f xs)) =
        pairReduce4 comb (mapLeafOption f (dropPanels 16 xs)) := by
    unfold pairReduce4
    rw [drop_pairReduce, drop_pairReduce, drop_pairReduce, drop_pairReduce, ← mapLeaf_drop]
  rw [← htake, ← hdrop]
  exact hsplit

/-- One-step 16-panel unrolling identity for `SupportLowPanelSpec`. -/
theorem evalSupportLowChunks_step (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt y0Pt a0I : DInterval) (j : Nat) (panels : List SupportLowPanelSpec) :
    pairReduce4 (combPanelSeg addLowVec)
        (mapLeafOption (supportLowLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I)
          (iterDrop16 j panels)) =
      evalSupportLowChunk16 ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I j panels ++
        pairReduce4 (combPanelSeg addLowVec)
          (mapLeafOption (supportLowLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I)
            (iterDrop16 (Nat.succ j) panels)) :=
  pairReduce4_split _ _ (iterDrop16 j panels)

/-- One-step 16-panel unrolling identity for `SupportHighPanelSpec`. -/
theorem evalSupportHighChunks_step (ns : List Nat) (rhoLo rhoHi R c : URat)
    (dPt m4Pt jsqPt a0I : DInterval) (j : Nat) (panels : List SupportHighPanelSpec) :
    pairReduce4 (combPanelSeg addHighVec)
        (mapLeafOption (supportHighLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I)
          (iterDrop16 j panels)) =
      evalSupportHighChunk16 ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I j panels ++
        pairReduce4 (combPanelSeg addHighVec)
          (mapLeafOption (supportHighLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I)
            (iterDrop16 (Nat.succ j) panels)) :=
  pairReduce4_split _ _ (iterDrop16 j panels)

private theorem treeReduce_succ_succ {α : Type} (comb : α → α → Option α)
    (fuel : Nat) (xs : List (Option α)) :
    treeReduceAux comb (Nat.succ (Nat.succ fuel)) xs =
      treeReduceAux comb (Nat.succ fuel) (pairReduceAux comb none xs) := by
  cases xs with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

/-- Modular 16-panel chunk assembly for `checkSupportSubcellSpec`. -/
theorem checkSupportSubcellSpec_of_chunks
    {ns : List Nat} {rhoLo rhoHi R bRhoHiLo eps target : URat}
    {dStripHi : SInt} {hLo hHi : URat} {sc : SupportSubcellSpec}
    {dPt m4Pt jsqPt y0Pt a0I : DInterval} {endN endH : SInt}
    {lowChunks : List (Option (PanelSeg (List (SInt × SInt))))}
    {highChunks : List (Option (PanelSeg (List SInt)))}
    (hbds : computeSubcellBounds rhoLo rhoHi R bRhoHiLo dStripHi hLo hHi sc =
      some (dPt, m4Pt, jsqPt, y0Pt))
    (ha0 : DInterval.profileA0Checked = some a0I)
    (hendN : endpointNUpperChecked eps = some endN)
    (hendH : endpointHUpperChecked eps = some endH)
    (hlow :
      pairReduce4 (combPanelSeg addLowVec)
        (mapLeafOption (supportLowLeaf ns rhoLo rhoHi R sc.c dPt m4Pt jsqPt y0Pt a0I)
          sc.lowPanels) = lowChunks)
    (hhigh :
      pairReduce4 (combPanelSeg addHighVec)
        (mapLeafOption (supportHighLeaf ns rhoLo rhoHi R sc.c dPt m4Pt jsqPt a0I)
          sc.highPanels) = highChunks)
    (hfin :
      checkSupportSubcellHeaderAndFinish ns rhoLo rhoHi R bRhoHiLo eps target
        hLo hHi sc endN endH lowChunks highChunks = true) :
    checkSupportSubcellSpec ns rhoLo rhoHi R bRhoHiLo eps target dStripHi hLo hHi sc = true := by
  unfold checkSupportSubcellHeaderAndFinish at hfin
  unfold checkSupportSubcellSpec
  rw [Bool.and_eq_true] at hfin ⊢
  refine ⟨hfin.1, ?_⟩
  rcases (Bool.and_eq_true _ _).mp hfin.2 with ⟨htau_ose, hbody⟩
  rw [Bool.and_eq_true]
  refine ⟨htau_ose, ?_⟩
  rw [hbds, ha0, hendN, hendH]
  dsimp only
  unfold checkSupportLowPanels checkSupportHighPanels
  have htr20 : ∀ {γ : Type} (c' : γ → γ → Option γ) (xs : List (Option γ)),
      treeReduceAux c' 20 xs = treeReduceAux c' 16 (pairReduce4 c' xs) := by
    intro γ c' xs
    unfold pairReduce4
    rw [treeReduce_succ_succ, treeReduce_succ_succ, treeReduce_succ_succ, treeReduce_succ_succ]
  have h1 :
      reduceContiguousSegments
        (supportLowLeaf ns rhoLo rhoHi R sc.c dPt m4Pt jsqPt y0Pt a0I)
        addLowVec eps sc.tau sc.lowPanels =
      finishPanelChunks addLowVec eps sc.tau lowChunks := by
    unfold reduceContiguousSegments finishPanelChunks
    rw [htr20, hlow]
  have h2 :
      reduceContiguousSegments
        (supportHighLeaf ns rhoLo rhoHi R sc.c dPt m4Pt jsqPt a0I)
        addHighVec sc.tau ⟨Nat.sub eps.den eps.num, eps.den⟩ sc.highPanels =
      finishPanelChunks addHighVec sc.tau ⟨Nat.sub eps.den eps.num, eps.den⟩ highChunks := by
    unfold reduceContiguousSegments finishPanelChunks
    rw [htr20, hhigh]
  rw [h1, h2]
  exact hbody

/-- Modular subcell assembly for `checkSupportHGroupSpec`. -/
theorem checkSupportHGroupSpec_of_subcells
    {ns : List Nat} {rhoLo rhoHi R bRhoHiLo eps target : URat}
    {dStripHi : SInt} {grp : SupportHGroupSpec}
    (hhead : checkSupportHGroupHeader rhoHi grp = true)
    (hsc : ∀ sc ∈ grp.subcells,
      checkSupportSubcellSpec ns rhoLo rhoHi R bRhoHiLo eps target dStripHi
        grp.hLo grp.hHi sc = true) :
    checkSupportHGroupSpec ns rhoLo rhoHi R bRhoHiLo eps target dStripHi grp = true := by
  unfold checkSupportHGroupSpec
  rw [Bool.and_eq_true, allBoolList_iff_forall]
  exact ⟨hhead, hsc⟩

/-- Modular `h`-group assembly for `checkSupportStripSpec`. -/
theorem checkSupportStripSpec_of_hGroups
    {ns : List Nat} {eps target : URat} {strip : SupportStripSpec} {dStripHi : SInt}
    (hhead : checkSupportStripHeader ns eps target strip = true)
    (hd : computeStripDBaseHi strip.rhoLo strip.rhoHi strip.R
      strip.bRhoHiHi strip.bRhoLoHi strip.sRhoLo = some dStripHi)
    (hgrps : ∀ grp ∈ strip.hGroups,
      checkSupportHGroupSpec ns strip.rhoLo strip.rhoHi strip.R strip.bRhoHiLo
        eps target dStripHi grp = true) :
    checkSupportStripSpec ns eps target strip = true := by
  unfold checkSupportStripSpec
  rw [Bool.and_eq_true, hd]
  dsimp only
  rw [allBoolList_iff_forall]
  exact ⟨hhead, hgrps⟩

/-- Modular strip assembly for `checkSupportCoverSpec`. -/
theorem checkSupportCoverSpec_of_strips
    {cover : SupportCoverSpec}
    (hhead : checkSupportCoverHeader cover = true)
    (hstrips : ∀ strip ∈ cover.strips,
      checkSupportStripSpec cover.ns cover.eps cover.target strip = true) :
    checkSupportCoverSpec cover = true := by
  unfold checkSupportCoverSpec
  rw [Bool.and_eq_true, allBoolList_iff_forall]
  exact ⟨hhead, hstrips⟩

/-! ### 2.2 Elementary & Kernel 2-Jet Soundness -/

theorem DInterval.mem_expNegFourChecked {x eI : DInterval} {u : ℝ}
    (h : DInterval.expNegFourChecked x = some eI) (hx : x.mem u) :
    eI.mem (Real.exp (-u)) := by
  unfold DInterval.expNegFourChecked at h
  cases hq : DInterval.expNegUnitChecked (DInterval.divNat x 4) with
  | none => rw [hq] at h; cases h
  | some eq =>
    rw [hq] at h
    injection h with heI
    subst heI
    have hdiv : (DInterval.divNat x 4).mem (u / 4) := by
      simpa using DInterval.mem_divNat hx (by decide : 1 ≤ 4)
    have h1 := DInterval.mem_expNegUnitChecked hq hdiv
    have h4 := DInterval.mem_sq (DInterval.mem_sq h1)
    have hexp : (Real.exp (-(u / 4)) ^ 2) ^ 2 = Real.exp (-u) := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      exact congrArg Real.exp (by push_cast; ring)
    rwa [hexp] at h4

theorem Jet2.enclosesOn_expNegFourChecked {J out : Jet2} {F : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.expNegFourChecked J = some out) (hJ : J.EnclosesOn F a b) :
    out.EnclosesOn (fun t => Real.exp (-F t)) a b := by
  unfold Jet2.expNegFourChecked at h
  cases he : DInterval.expNegFourChecked J.v with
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
    have he_mem := DInterval.mem_expNegFourChecked he hFv
    exact ⟨he_mem,
      DInterval.mem_mul (DInterval.mem_neg he_mem) hFd,
      DInterval.mem_mul he_mem (DInterval.mem_sub (DInterval.mem_sq hFd) hFdd)⟩

theorem le_of_sharpenedTail4UpperChecked {n : Nat} {c tau : URat} {out : SInt}
    (h : sharpenedTail4UpperChecked n c tau = some out) :
    (Real.exp (-((n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2)) *
      (1 / ((n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2) -
        1 / ((n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2 + 1) ^ 2)) /
      (2 * Real.pi) ≤ out.toReal := by
  let aR : ℝ := (n : ℝ) * c.toReal ^ 2 * tau.toReal ^ 2 / 2
  have hexpA_eq : Real.exp (-((c.toReal * tau.toReal) ^ 2 / 2)) ^ n = Real.exp (-aR) := by
    rw [← Real.exp_nat_mul]
    exact congrArg Real.exp (by dsimp only [aR]; ring)
  have ha_eq : (n : ℝ) * ((c.toReal * tau.toReal) ^ 2 / 2) = aR := by
    dsimp only [aR]; ring
  unfold sharpenedTail4UpperChecked at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨_, hc_pos⟩, htau_pos⟩
  have hc_val : c.valid = true := c.valid_of_pos hc_pos
  have htau_val : tau.valid = true := tau.valid_of_pos htau_pos
  have hu_val : (⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ : URat).valid = true := by
    unfold URat.valid at hc_val htau_val ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hc_val) (Nat.le_of_ble_eq_true htau_val))
  have hu_eq : (⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ : URat).toReal =
      c.toReal * tau.toReal := by
    unfold URat.toReal; change ((c.num * tau.num : Nat) : ℝ) / ((c.den * tau.den : Nat) : ℝ) = _
    push_cast; ring
  have hu_mem : (DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩).mem
      (c.toReal * tau.toReal) := hu_eq ▸ DInterval.mem_ofURat hu_val
  generalize DInterval.ofURat ⟨Nat.mul c.num tau.num, Nat.mul c.den tau.den⟩ = uI at h hu_mem
  dsimp (config := { proj := false }) only at h
  cases he1 : DInterval.expNegFourChecked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => rw [he1] at h; cases h
  | some e1 =>
    rw [he1] at h
    simp (config := { proj := false }) only [DInterval.letForce_eq, SInt.letForce_eq] at h
    obtain ⟨hg2, hout⟩ := opt_ite_some h
    simp only [Bool.and_eq_true] at hg2
    rcases hg2 with ⟨⟨ha_posG, ha1_posG⟩, h2pi_posG⟩
    have hhalf_mem : (DInterval.divNat (DInterval.sq uI) 2).mem ((c.toReal * tau.toReal) ^ 2 / 2) := by
      simpa using DInterval.mem_divNat (DInterval.mem_sq hu_mem) (by decide : 1 ≤ 2)
    have he1_mem := DInterval.mem_expNegFourChecked he1 hhalf_mem
    have hexpA_mem : (DInterval.pow e1 n).mem (Real.exp (-aR)) :=
      hexpA_eq ▸ DInterval.mem_pow he1_mem n
    have ha_mem : (DInterval.mul (DInterval.ofNat n) (DInterval.divNat (DInterval.sq uI) 2)).mem aR :=
      ha_eq ▸ DInterval.mem_mul (DInterval.mem_ofNat n) hhalf_mem
    have ha1_mem := DInterval.mem_sq (DInterval.mem_add ha_mem (by simpa using DInterval.mem_ofNat 1))
    have h2pi_mem : (DInterval.mul (DInterval.ofNat 2) DInterval.pi).mem (2 * Real.pi) :=
      DInterval.mem_mul (by simpa using DInterval.mem_ofNat 2) DInterval.mem_pi
    have hbr_mem := DInterval.mem_sub
      (DInterval.mem_invPos ha_posG ha_mem) (DInterval.mem_invPos ha1_posG ha1_mem)
    have hres_mem := DInterval.mem_divPos h2pi_posG
      (DInterval.mem_mul hexpA_mem hbr_mem) h2pi_mem
    rw [← hout]
    exact hres_mem.2

private def qseCoefReal (k : Nat) : ℝ :=
  (-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ))

private theorem qseCoefVal_mem {k : Nat} (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    (qseCoefVal k).mem (qseCoefReal k) := by
  interval_cases k <;> {
    unfold qseCoefVal qseCoefReal DInterval.mem SInt.toReal SInt.toInt
    rw [prawitzGridScale_eq]
    norm_num [Nat.factorial]
  }

private def csqCoefReal (k : Nat) : ℝ :=
  (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)

private theorem csqCoefVal_mem {k : Nat} (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    (csqCoefVal k).mem (csqCoefReal k) := by
  interval_cases k <;> {
    unfold csqCoefVal csqCoefReal DInterval.mem SInt.toReal SInt.toInt
    rw [prawitzGridScale_eq]
    norm_num [Nat.factorial]
  }

private def qseHornerReal (x : ℝ) : Nat → ℝ
  | 0 => qseCoefReal 9
  | j + 1 => qseHornerReal x j * x + qseCoefReal (8 - j)

private def csqHornerReal (x : ℝ) : Nat → ℝ
  | 0 => csqCoefReal 9
  | j + 1 => csqHornerReal x j * x + csqCoefReal (8 - j)

private theorem qseHornerAux_encloses {u2Jet : Jet2} {G : ℝ → ℝ} {a b : ℝ}
    (hu2 : u2Jet.EnclosesOn G a b) (m : Nat) (hm : m ≤ 7) :
    (qseHornerAux u2Jet m).EnclosesOn (fun t => qseHornerReal (G t) m) a b := by
  induction m with
  | zero =>
    unfold qseHornerAux qseHornerReal
    exact Jet2.enclosesOn_const (qseCoefVal_mem (by decide) (by decide)) a b
  | succ j ih =>
    unfold qseHornerAux qseHornerReal
    have hj : j ≤ 6 := by omega
    have hk2 : 2 ≤ Nat.sub 8 j := by change 2 ≤ 8 - j; omega
    have hk9 : Nat.sub 8 j ≤ 9 := by change 8 - j ≤ 9; omega
    exact Jet2.enclosesOn_add
      (Jet2.enclosesOn_mul (ih (by omega)) hu2)
      (Jet2.enclosesOn_const (by simpa using qseCoefVal_mem hk2 hk9) a b)

private theorem csqHornerAux_encloses {u2Jet : Jet2} {G : ℝ → ℝ} {a b : ℝ}
    (hu2 : u2Jet.EnclosesOn G a b) (m : Nat) (hm : m ≤ 7) :
    (csqHornerAux u2Jet m).EnclosesOn (fun t => csqHornerReal (G t) m) a b := by
  induction m with
  | zero =>
    unfold csqHornerAux csqHornerReal
    exact Jet2.enclosesOn_const (csqCoefVal_mem (by decide) (by decide)) a b
  | succ j ih =>
    unfold csqHornerAux csqHornerReal
    have hk2 : 2 ≤ Nat.sub 8 j := by change 2 ≤ 8 - j; omega
    have hk9 : Nat.sub 8 j ≤ 9 := by change 8 - j ≤ 9; omega
    exact Jet2.enclosesOn_add
      (Jet2.enclosesOn_mul (ih (by omega)) hu2)
      (Jet2.enclosesOn_const (by simpa using csqCoefVal_mem hk2 hk9) a b)

private theorem qseHornerReal_eq_poly (u : ℝ) :
    u * qseHornerReal (u ^ 2) 7 = quadSubExpDivCubePoly u := by
  unfold quadSubExpDivCubePoly
  have hmap : Finset.Icc 2 9 = (Finset.range 8).image (fun j => j + 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨k - 2, by omega, by omega⟩, fun ⟨j, hj, hk⟩ => by omega⟩
  rw [hmap, Finset.sum_image (fun _ _ _ _ h => by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp only [qseHornerReal, qseCoefReal]
  ring

private theorem csqHornerReal_eq_poly (u : ℝ) :
    u * csqHornerReal (u ^ 2) 7 = cosSubQuadDivCubePoly u := by
  unfold cosSubQuadDivCubePoly
  have hmap : Finset.Icc 2 9 = (Finset.range 8).image (fun j => j + 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨k - 2, by omega, by omega⟩, fun ⟨j, hj, hk⟩ => by omega⟩
  rw [hmap, Finset.sum_image (fun _ _ _ _ h => by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  dsimp only [csqHornerReal, csqCoefReal]
  ring

theorem Jet2.enclosesOn_quadSubExpDivCubeChecked {a b c : URat} {out : Jet2}
    (h : Jet2.quadSubExpDivCubeChecked a b c = some out) :
    out.EnclosesOn (fun t => quadSubExpDivCubeReal (c.toReal * t)) a.toReal b.toReal := by
  unfold Jet2.quadSubExpDivCubeChecked at h
  simp (config := { proj := false }) only [Jet2.letForce_eq] at h
  obtain ⟨hg, rfl⟩ := opt_ite_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨ha_pos, hb_val⟩, hc_pos⟩, _⟩
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have hc_val : c.valid = true := c.valid_of_pos hc_pos
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hc_r_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
  set bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
  have hbc_val : bc.valid = true := by
    unfold URat.valid at hb_val hc_val ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hb_val) (Nat.le_of_ble_eq_true hc_val))
  have hbc_eq : bc.toReal = c.toReal * b.toReal := by
    unfold URat.toReal; change ((b.num * c.num : Nat) : ℝ) / ((b.den * c.den : Nat) : ℝ) = _
    push_cast; ring
  have hu_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
  have hpoly_enc0 := Jet2.enclosesOn_mul hu_enc
    (qseHornerAux_encloses (Jet2.enclosesOn_sq hu_enc) 7 (by decide))
  have hpoly_fn :
      (fun t => c.toReal * t * qseHornerReal ((c.toReal * t) ^ 2) 7) =
        fun t => quadSubExpDivCubePoly (c.toReal * t) :=
    funext fun t => qseHornerReal_eq_poly (c.toReal * t)
  rw [hpoly_fn] at hpoly_enc0
  rcases hpoly_enc0 with ⟨P₁, P₂, hP_d1, hP_d2, hPm⟩
  set uMax := c.toReal * b.toReal
  set uMaxI := DInterval.ofURat bc
  have huMaxI : uMaxI.mem uMax := hbc_eq ▸ DInterval.mem_ofURat hbc_val
  have hcI : (DInterval.ofURat c).mem c.toReal := DInterval.mem_ofURat hc_val
  set uMax15 := DInterval.pow uMaxI 15
  set uMax16 := DInterval.mul uMax15 uMaxI
  set uMax17 := DInterval.mul uMax16 uMaxI
  have hu15 : uMax15.mem (uMax ^ 15) := DInterval.mem_pow huMaxI 15
  have hu16 : uMax16.mem (uMax ^ 16) := by rw [pow_succ _ 15]; exact DInterval.mem_mul hu15 huMaxI
  have hu17 : uMax17.mem (uMax ^ 17) := by rw [pow_succ _ 16]; exact DInterval.mem_mul hu16 huMaxI
  let R₁ : ℝ → ℝ := fun s =>
    c.toReal * (3 * expNegTaylorRem 10 ((c.toReal * s) ^ 2 / 2) / (c.toReal * s) ^ 4 +
      expNegTaylorRem 9 ((c.toReal * s) ^ 2 / 2) / (c.toReal * s) ^ 2)
  let R₂ : ℝ → ℝ := fun s =>
    c.toReal ^ 2 * (-12 * expNegTaylorRem 10 ((c.toReal * s) ^ 2 / 2) / (c.toReal * s) ^ 5 -
      5 * expNegTaylorRem 9 ((c.toReal * s) ^ 2 / 2) / (c.toReal * s) ^ 3 -
      expNegTaylorRem 8 ((c.toReal * s) ^ 2 / 2) / (c.toReal * s))
  refine ⟨fun t => P₁ t + R₁ t, fun t => P₂ t + R₂ t,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    have hrem := (quadSubExpDivCube_rem_bounds hc_r_pos ht_pos
      (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)).1
    have hadd := (hP_d1 t ht).add hrem
    have hfn :
        ((fun s => quadSubExpDivCubePoly (c.toReal * s)) +
            fun s => quadSubExpDivCubeReal (c.toReal * s) - quadSubExpDivCubePoly (c.toReal * s)) =
          fun s => quadSubExpDivCubeReal (c.toReal * s) := funext fun s => by simp
    rwa [hfn] at hadd
  · have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    exact (hP_d2 t ht).add
      (quadSubExpDivCube_rem_bounds hc_r_pos ht_pos
        (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)).2.1
  · obtain ⟨hPv, hPd, hPdd⟩ := hPm t ht
    have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    obtain ⟨_, _, hb0, hb1, hb2⟩ := quadSubExpDivCube_rem_bounds hc_r_pos ht_pos
      (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)
    have he0_mem := DInterval.mem_divNat hu17 (by decide : 1 ≤ 3715891200)
    have he1_mem := DInterval.mem_divNat
      (by simpa using (DInterval.mem_mulNat 23 (DInterval.mem_mul hcI hu16)))
      (by decide : 1 ≤ 3715891200)
    have he2_mem := DInterval.mem_divNat
      (by simpa using (DInterval.mem_mulNat 472 (DInterval.mem_mul (DInterval.mem_sq hcI) hu15)))
      (by decide : 1 ≤ 3715891200)
    have hden_cast : ((3715891200 : Nat) : ℝ) = 3715891200 := by norm_num
    rw [hden_cast] at he0_mem he1_mem he2_mem
    dsimp only [uMax] at he0_mem he1_mem he2_mem
    rw [← mul_assoc] at he1_mem he2_mem
    let e0 := (DInterval.divNat uMax17 3715891200).hi
    let e1 := (DInterval.divNat (DInterval.mulNat 23 (DInterval.mul (DInterval.ofURat c) uMax16))
      3715891200).hi
    let e2 := (DInterval.divNat
      (DInterval.mulNat 472 (DInterval.mul (DInterval.sq (DInterval.ofURat c)) uMax15))
      3715891200).hi
    have hr0 : (⟨SInt.negate e0, e0⟩ : DInterval).mem
        (quadSubExpDivCubeReal (c.toReal * t) - quadSubExpDivCubePoly (c.toReal * t)) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb0.trans he0_mem.2)
    have hr1 : (⟨SInt.negate e1, e1⟩ : DInterval).mem (R₁ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb1.trans he1_mem.2)
    have hr2 : (⟨SInt.negate e2, e2⟩ : DInterval).mem (R₂ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb2.trans he2_mem.2)
    have hv := DInterval.mem_add hPv hr0
    rw [add_sub_cancel] at hv
    exact ⟨hv, DInterval.mem_add hPd hr1, DInterval.mem_add hPdd hr2⟩

theorem Jet2.enclosesOn_cosSubQuadDivCubeChecked {a b c : URat} {out : Jet2}
    (h : Jet2.cosSubQuadDivCubeChecked a b c = some out) :
    out.EnclosesOn (fun t => cosSubQuadDivCubeReal (c.toReal * t)) a.toReal b.toReal := by
  unfold Jet2.cosSubQuadDivCubeChecked at h
  simp (config := { proj := false }) only [Jet2.letForce_eq] at h
  obtain ⟨hg, rfl⟩ := opt_ite_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨ha_pos, hb_val⟩, hc_pos⟩, _⟩
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have hc_val : c.valid = true := c.valid_of_pos hc_pos
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hc_r_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
  set bc : URat := ⟨Nat.mul b.num c.num, Nat.mul b.den c.den⟩
  have hbc_val : bc.valid = true := by
    unfold URat.valid at hb_val hc_val ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hb_val) (Nat.le_of_ble_eq_true hc_val))
  have hbc_eq : bc.toReal = c.toReal * b.toReal := by
    unfold URat.toReal; change ((b.num * c.num : Nat) : ℝ) / ((b.den * c.den : Nat) : ℝ) = _
    push_cast; ring
  have hu_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
  have hpoly_enc0 := Jet2.enclosesOn_mul hu_enc
    (csqHornerAux_encloses (Jet2.enclosesOn_sq hu_enc) 7 (by decide))
  have hpoly_fn :
      (fun t => c.toReal * t * csqHornerReal ((c.toReal * t) ^ 2) 7) =
        fun t => cosSubQuadDivCubePoly (c.toReal * t) :=
    funext fun t => csqHornerReal_eq_poly (c.toReal * t)
  rw [hpoly_fn] at hpoly_enc0
  rcases hpoly_enc0 with ⟨P₁, P₂, hP_d1, hP_d2, hPm⟩
  set uMax := c.toReal * b.toReal
  set uMaxI := DInterval.ofURat bc
  have huMaxI : uMaxI.mem uMax := hbc_eq ▸ DInterval.mem_ofURat hbc_val
  have hcI : (DInterval.ofURat c).mem c.toReal := DInterval.mem_ofURat hc_val
  set uMax15 := DInterval.pow uMaxI 15
  set uMax16 := DInterval.mul uMax15 uMaxI
  set uMax17 := DInterval.mul uMax16 uMaxI
  have hu15 : uMax15.mem (uMax ^ 15) := DInterval.mem_pow huMaxI 15
  have hu16 : uMax16.mem (uMax ^ 16) := by rw [pow_succ _ 15]; exact DInterval.mem_mul hu15 huMaxI
  have hu17 : uMax17.mem (uMax ^ 17) := by rw [pow_succ _ 16]; exact DInterval.mem_mul hu16 huMaxI
  let R₁ : ℝ → ℝ := fun s =>
    c.toReal * (-(expImagTaylorRem 19 (c.toReal * s)).im / (c.toReal * s) ^ 3 -
      3 * (expImagTaylorRem 20 (c.toReal * s)).re / (c.toReal * s) ^ 4)
  let R₂ : ℝ → ℝ := fun s =>
    c.toReal ^ 2 * (-(expImagTaylorRem 18 (c.toReal * s)).re / (c.toReal * s) ^ 3 +
      6 * (expImagTaylorRem 19 (c.toReal * s)).im / (c.toReal * s) ^ 4 +
      12 * (expImagTaylorRem 20 (c.toReal * s)).re / (c.toReal * s) ^ 5)
  refine ⟨fun t => P₁ t + R₁ t, fun t => P₂ t + R₂ t,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    have hrem := (cosSubQuadDivCube_rem_bounds hc_r_pos ht_pos
      (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)).1
    have hadd := (hP_d1 t ht).add hrem
    have hfn :
        ((fun s => cosSubQuadDivCubePoly (c.toReal * s)) +
            fun s => cosSubQuadDivCubeReal (c.toReal * s) - cosSubQuadDivCubePoly (c.toReal * s)) =
          fun s => cosSubQuadDivCubeReal (c.toReal * s) := funext fun s => by simp
    rwa [hfn] at hadd
  · have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    exact (hP_d2 t ht).add
      (cosSubQuadDivCube_rem_bounds hc_r_pos ht_pos
        (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)).2.1
  · obtain ⟨hPv, hPd, hPdd⟩ := hPm t ht
    have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    obtain ⟨_, _, hb0, hb1, hb2⟩ := cosSubQuadDivCube_rem_bounds hc_r_pos ht_pos
      (mul_le_mul_of_nonneg_left ht.2 hc_r_pos.le)
    have he0_mem := DInterval.mem_divNat hu17 (by decide : 1 ≤ 3715891200)
    have he1_mem := DInterval.mem_divNat
      (by simpa using (DInterval.mem_mulNat 23 (DInterval.mem_mul hcI hu16)))
      (by decide : 1 ≤ 3715891200)
    have he2_mem := DInterval.mem_divNat
      (by simpa using (DInterval.mem_mulNat 512 (DInterval.mem_mul (DInterval.mem_sq hcI) hu15)))
      (by decide : 1 ≤ 3715891200)
    have hden_cast : ((3715891200 : Nat) : ℝ) = 3715891200 := by norm_num
    rw [hden_cast] at he0_mem he1_mem he2_mem
    dsimp only [uMax] at he0_mem he1_mem he2_mem
    rw [← mul_assoc] at he1_mem he2_mem
    let e0 := (DInterval.divNat uMax17 3715891200).hi
    let e1 := (DInterval.divNat (DInterval.mulNat 23 (DInterval.mul (DInterval.ofURat c) uMax16))
      3715891200).hi
    let e2 := (DInterval.divNat
      (DInterval.mulNat 512 (DInterval.mul (DInterval.sq (DInterval.ofURat c)) uMax15))
      3715891200).hi
    have hr0 : (⟨SInt.negate e0, e0⟩ : DInterval).mem
        (cosSubQuadDivCubeReal (c.toReal * t) - cosSubQuadDivCubePoly (c.toReal * t)) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb0.trans he0_mem.2)
    have hr1 : (⟨SInt.negate e1, e1⟩ : DInterval).mem (R₁ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb1.trans he1_mem.2)
    have hr2 : (⟨SInt.negate e2, e2⟩ : DInterval).mem (R₂ t) := by
      dsimp [DInterval.mem]; rw [SInt.toReal_negate]; exact abs_le.mp (hb2.trans he2_mem.2)
    have hv := DInterval.mem_add hPv hr0
    rw [add_sub_cancel] at hv
    exact ⟨hv, DInterval.mem_add hPd hr1, DInterval.mem_add hPdd hr2⟩

theorem Jet2.enclosesOn_cotSurplusLChecked {X out : Jet2} {f : ℝ → ℝ} {a b : ℝ}
    (h : Jet2.cotSurplusLChecked X = some out) (hX : X.EnclosesOn f a b) :
    out.EnclosesOn (fun t => cotSurplusRationalL (f t)) a b ∧
      ∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ 6 / 5 := by
  unfold Jet2.cotSurplusLChecked at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  rw [Bool.and_eq_true] at hg
  have hX2 := Jet2.enclosesOn_sq hX
  have hX4 : (Jet2.sq (Jet2.sq X)).EnclosesOn (fun t => f t ^ 4) a b := by
    have h4 := Jet2.enclosesOn_sq hX2
    have hfn : (fun t => (f t ^ 2) ^ 2) = fun t => f t ^ 4 := funext fun t => by ring
    rwa [hfn] at h4
  have hX6 : (Jet2.mul (Jet2.sq (Jet2.sq X)) (Jet2.sq X)).EnclosesOn (fun t => f t ^ 6) a b := by
    have h6 := Jet2.enclosesOn_mul hX4 hX2
    have hfn : (fun t => f t ^ 4 * f t ^ 2) = fun t => f t ^ 6 := funext fun t => by ring
    rwa [hfn] at h6
  have h13 : (DInterval.ofURat ⟨1, 3⟩).mem (1 / 3 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨1, 3⟩) (by decide)
    simpa [URat.toReal] using hm
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hnumFac := Jet2.enclosesOn_add
    (Jet2.enclosesOn_sub (Jet2.enclosesOn_const h13 a b)
      (Jet2.enclosesOn_divNat hX2 (by decide : 1 ≤ 30)))
    (Jet2.enclosesOn_divNat hX4 (by decide : 1 ≤ 840))
  have hnum := Jet2.enclosesOn_mul hX hnumFac
  have hden := Jet2.enclosesOn_sub
    (Jet2.enclosesOn_add
      (Jet2.enclosesOn_sub (Jet2.enclosesOn_const h1 a b)
        (Jet2.enclosesOn_divNat hX2 (by decide : 1 ≤ 6)))
      (Jet2.enclosesOn_divNat hX4 (by decide : 1 ≤ 120)))
    (Jet2.enclosesOn_divNat hX6 (by decide : 1 ≤ 5040))
  have hquot := Jet2.enclosesOn_divPosChecked h hnum hden
  have hcot_fn :
      (fun t => cotSurplusRationalL (f t)) =
        fun t =>
          (f t * ((1 / 3 - f t ^ 2 / (30 : Nat)) + f t ^ 4 / (840 : Nat))) /
            (((1 - f t ^ 2 / (6 : Nat)) + f t ^ 4 / (120 : Nat)) - f t ^ 6 / (5040 : Nat)) := by
    ext t; unfold cotSurplusRationalL; norm_num
  rw [hcot_fn]
  refine ⟨hquot, fun t ht => ?_⟩
  have hfv := hX.mem_v ht
  have hlo0 : 0 ≤ X.v.lo.toReal := (DInterval.nonnegGuard_iff X.v).mp hg.1
  have hhi65 : X.v.hi.toReal ≤ 6 / 5 := by
    have hble := (SInt.ble_iff_toReal_le X.v.hi (DInterval.ofURat ⟨6, 5⟩).lo).mp hg.2
    have h65 : (DInterval.ofURat ⟨6, 5⟩).lo.toReal ≤ 6 / 5 := by
      have hm := (DInterval.mem_ofURat (q := ⟨6, 5⟩) (by decide)).1
      simpa [URat.toReal] using hm
    exact hble.trans h65
  exact ⟨hlo0.trans hfv.1, hfv.2.trans hhi65⟩

/-- `(a, b)`-independent real majorant for `Jet2.sharpKernelModeChecked`. -/
def sharpKernelMajorant (mode : KernelMode) (t : ℝ) : ℝ :=
  match mode with
  | .exact => kernelModeMajorant .exact t
  | .upper => (1 - t) * Real.sqrt (1 + cotSurplusRationalL (Real.pi * (1 - t)) ^ 2)

theorem Jet2.enclosesOn_sharpKernelModeChecked {a b : URat} {mode : KernelMode} {KJet : Jet2}
    (h : Jet2.sharpKernelModeChecked a b mode = some KJet) :
    KJet.EnclosesOn (sharpKernelMajorant mode) a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal, ‖prawitzKernelK2 t‖ ≤ sharpKernelMajorant mode t := by
  cases mode with
  | exact =>
    unfold Jet2.sharpKernelModeChecked at h
    exact Jet2.enclosesOn_kernelModeMajorant h
  | upper =>
    unfold Jet2.sharpKernelModeChecked at h
    obtain ⟨hg, h⟩ := opt_ite_bind_some h
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨ha_pos, hb_lt1⟩, _⟩, _⟩
    have ha_val : a.valid = true := a.valid_of_pos ha_pos
    have hb_val : b.valid = true := b.valid_of_ltVal_one hb_lt1
    have hb_lt_one : b.toReal < 1 := by
      have hlt := b.toReal_lt_of_ltVal hb_val (by decide) hb_lt1
      simpa [URat.toReal] using hlt
    have htJet := Jet2.enclosesOn_var ha_val hb_val
    have honeJet := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1)
      a.toReal b.toReal
    have hrJet := Jet2.enclosesOn_sub honeJet htJet
    have hpiJet := Jet2.enclosesOn_const DInterval.mem_pi a.toReal b.toReal
    dsimp (config := { proj := false }) only at h
    cases hcot : Jet2.cotSurplusLChecked
        (Jet2.mul (Jet2.const DInterval.pi) (Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.var a b))) with
    | none => rw [hcot] at h; cases h
    | some cotJet =>
      rw [hcot] at h
      dsimp (config := { proj := false }) only at h
      cases hsq : Jet2.sqrtChecked (Jet2.add (Jet2.const (DInterval.ofNat 1)) (Jet2.sq cotJet)) with
      | none => rw [hsq] at h; cases h
      | some sqJet =>
        rw [hsq] at h
        dsimp (config := { proj := false }) only at h
        rw [Jet2.letForce_eq] at h
        injection h with hKJet
        obtain ⟨hcot_enc, hcot_dom⟩ :=
          Jet2.enclosesOn_cotSurplusLChecked hcot (Jet2.enclosesOn_mul hpiJet hrJet)
        have hsq_enc := Jet2.enclosesOn_sqrtChecked hsq
          (Jet2.enclosesOn_add honeJet (Jet2.enclosesOn_sq hcot_enc))
        rw [← hKJet]
        refine ⟨Jet2.enclosesOn_mul hrJet hsq_enc, fun t ht => ?_⟩
        dsimp only [sharpKernelMajorant]
        have ht_lt1 : t < 1 := ht.2.trans_lt hb_lt_one
        have hr_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
        rw [norm_prawitzKernelK2_eq_of_ne_one ht_lt1.ne, abs_of_pos hr_pos]
        have hpir_mem : Real.pi * (1 - t) ∈ Set.Ioc 0 (6 / 5) :=
          ⟨mul_pos Real.pi_pos hr_pos, (hcot_dom t ht).2⟩
        obtain ⟨hnn, hub⟩ := cotSurplus_bounds_on_Ioc_six_fifths hpir_mem
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr_pos.le
        exact add_le_add_right (pow_le_pow_left₀ hnn hub 2) 1

/-- `(a, b)`-independent real majorant for `Jet2.sharpNormalCorrChecked`. -/
def sharpNormalCorrMajorant (useRational : Bool) (t : ℝ) : ℝ :=
  if useRational then
    (1 - t) * Real.sqrt (1 + cotSurplusRationalL (Real.pi * t) ^ 2)
  else
    Real.sqrt ((1 - t) ^ 2 +
      (((1 - t) * Real.cos (Real.pi * t)) / Real.sin (Real.pi * t) +
        1 / Real.pi - 1 / (Real.pi * t)) ^ 2)

theorem Jet2.enclosesOn_sharpNormalCorrChecked {useRational : Bool} {a b : URat} {CJet : Jet2}
    (h : Jet2.sharpNormalCorrChecked useRational a b = some CJet) :
    CJet.EnclosesOn (sharpNormalCorrMajorant useRational) a.toReal b.toReal ∧
      ∀ t ∈ Set.Icc a.toReal b.toReal,
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤
          sharpNormalCorrMajorant useRational t := by
  unfold Jet2.sharpNormalCorrChecked at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨ha_pos, hb_lt1⟩, _⟩
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have hb_val : b.valid = true := b.valid_of_ltVal_one hb_lt1
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hb_lt_one : b.toReal < 1 := by
    have hlt := b.toReal_lt_of_ltVal hb_val (by decide) hb_lt1
    simpa [URat.toReal] using hlt
  have htJet := Jet2.enclosesOn_var ha_val hb_val
  have honeJet := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a.toReal b.toReal
  have hrJet := Jet2.enclosesOn_sub honeJet htJet
  have hpiJet := Jet2.enclosesOn_const DInterval.mem_pi a.toReal b.toReal
  have hpitJet := Jet2.enclosesOn_mul hpiJet htJet
  dsimp (config := { proj := false }) only at h
  cases useRational with
  | true =>
    simp (config := { proj := false }) only [↓reduceIte] at h
    unfold sharpNormalCorrMajorant
    simp only [↓reduceIte]
    cases hcot : Jet2.cotSurplusLChecked
        (Jet2.mul (Jet2.const DInterval.pi) (Jet2.var a b)) with
    | none => rw [hcot] at h; cases h
    | some cotJet =>
      rw [hcot] at h
      dsimp (config := { proj := false }) only at h
      cases hsq : Jet2.sqrtChecked (Jet2.add (Jet2.const (DInterval.ofNat 1)) (Jet2.sq cotJet)) with
      | none => rw [hsq] at h; cases h
      | some sqJet =>
        rw [hsq] at h
        dsimp (config := { proj := false }) only at h
        rw [Jet2.letForce_eq] at h
        injection h with hCJet
        obtain ⟨hcot_enc, hcot_dom⟩ := Jet2.enclosesOn_cotSurplusLChecked hcot hpitJet
        have hsq_enc := Jet2.enclosesOn_sqrtChecked hsq
          (Jet2.enclosesOn_add honeJet (Jet2.enclosesOn_sq hcot_enc))
        rw [← hCJet]
        refine ⟨Jet2.enclosesOn_mul hrJet hsq_enc, fun t ht => ?_⟩
        have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
        have ht_lt1 : t < 1 := ht.2.trans_lt hb_lt_one
        have hr_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
        rw [norm_prawitzKernelK2_sub_I_div_eq ht_pos.ne', abs_of_pos hr_pos]
        have hpit_mem : Real.pi * t ∈ Set.Ioc 0 (6 / 5) :=
          ⟨mul_pos Real.pi_pos ht_pos, (hcot_dom t ht).2⟩
        obtain ⟨hnn, hub⟩ := cotSurplus_bounds_on_Ioc_six_fifths hpit_mem
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr_pos.le
        exact add_le_add_right (pow_le_pow_left₀ hnn hub 2) 1
  | false =>
    simp (config := { proj := false }) only [Bool.false_eq_true, ↓reduceIte] at h
    unfold sharpNormalCorrMajorant
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hsc : Jet2.sinCosChecked (Jet2.mul (Jet2.const DInterval.pi) (Jet2.var a b)) with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨sJet, cJet⟩
      cases hinv : Jet2.invPosChecked (Jet2.mul (Jet2.const DInterval.pi) (Jet2.var a b)) with
      | none => rw [hsc, hinv] at h; cases h
      | some invPitJet =>
        rw [hsc, hinv] at h
        dsimp (config := { proj := false }) only at h
        cases hq : Jet2.divPosChecked
            (Jet2.mul (Jet2.sub (Jet2.const (DInterval.ofNat 1)) (Jet2.var a b)) cJet) sJet with
        | none => rw [hq] at h; cases h
        | some quotJet =>
          rw [hq] at h
          dsimp (config := { proj := false }) only at h
          obtain ⟨hs_enc, hc_enc⟩ := Jet2.enclosesOn_sinCosChecked hsc hpitJet
          have hinv_enc := Jet2.enclosesOn_invPosChecked hinv hpitJet
          have hq_enc := Jet2.enclosesOn_divPosChecked hq (Jet2.enclosesOn_mul hrJet hc_enc) hs_enc
          have him_enc := Jet2.enclosesOn_sub
            (Jet2.enclosesOn_add hq_enc
              (Jet2.enclosesOn_const DInterval.mem_invPiVal a.toReal b.toReal))
            hinv_enc
          have hrad_enc := Jet2.enclosesOn_add (Jet2.enclosesOn_sq hrJet) (Jet2.enclosesOn_sq him_enc)
          have hC_enc := Jet2.enclosesOn_sqrtChecked h hrad_enc
          refine ⟨hC_enc, fun t _ => ?_⟩
          apply le_of_eq
          have hI_re : (Complex.I / ((Real.pi * t : ℝ) : ℂ)).re = 0 := by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp
          have hI_im : (Complex.I / ((Real.pi * t : ℝ) : ℂ)).im = 1 / (Real.pi * t) := by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp [one_div]
          rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, prawitzKernelK2_re, hI_re, sub_zero,
            Complex.sub_im, prawitzKernelK2_im, hI_im]
          unfold prawitzCotReal
          rw [← mul_div_assoc]

/-! ### 2.3 Real-Part Residuals (`δ_0`, `δ_1`) and `SupportModulusMode` Soundness -/

/-- `(a, b)`-independent divided-`u^3` lower real-part residual. -/
def deltaLoReal (c rhoLo R : URat) (mode : ReLoMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  match mode with
  | .cos => cosSubQuadDivCubeReal u + quadSubExpDivCubeReal u
  | .poly6 =>
      quadSubExpDivCubeReal u +
        rhoLo.toReal ^ 2 * (u * (1 - R.toReal ^ 2 * u ^ 2 / 30)) / 24

/-- `(a, b)`-independent divided-`u^3` upper real-part residual. -/
def deltaHiReal (c rhoHi : URat) (m4Val : ℝ) (mode : ReHiMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  match mode with
  | .cosAdd => cosSubQuadDivCubeReal u + quadSubExpDivCubeReal u + (rhoHi.toReal - 1) / 6
  | .poly4 => quadSubExpDivCubeReal u + m4Val * u / 24

/-- `(a, b)`-independent direct real-part lower majorant for `.coord`. -/
def reLoReal (c rhoLo R : URat) (mode : ReLoMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  match mode with
  | .cos => Real.cos u
  | .poly6 =>
      (1 - u ^ 2 / 2) +
        rhoLo.toReal ^ 2 * (u ^ 4 * (1 - R.toReal ^ 2 * u ^ 2 / 30)) / 24

/-- `(a, b)`-independent direct real-part upper majorant for `.coord`. -/
def reHiReal (c rhoHi : URat) (m4Val : ℝ) (mode : ReHiMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  match mode with
  | .cosAdd => Real.cos u + (rhoHi.toReal - 1) / 6 * u ^ 3
  | .poly4 => (1 - u ^ 2 / 2) + m4Val * u ^ 4 / 24

/-- `(a, b)`-independent bounded-support modulus majorant. -/
def supportModulusMajorant (rhoLo rhoHi R c : URat) (dVal m4Val jsqVal : ℝ)
    (mode : SupportModulusMode) (t : ℝ) : ℝ :=
  let u := c.toReal * t
  match mode with
  | .one => 1
  | .line => Real.sqrt ((1 - u ^ 2) + (2 * fourierProfileKappa * dVal) * u ^ 3)
  | .curve => Real.sqrt (1 - (2 * fourierProfileA0 / dVal ^ 2) * (1 - Real.cos (dVal * u)))
  | .coord reLo reHi reSq =>
      Real.sqrt ((sqChoiceReal reSq (reLoReal c rhoLo R reLo t)
        (reHiReal c rhoHi m4Val reHi t) + jsqVal * u ^ 6) + (1 : ℝ) / 1099511627776)

private theorem leVal_one_trans {rhoLo rhoHi : URat}
    (hrLo_val : rhoLo.valid = true)
    (h1 : URat.leVal ⟨1, 1⟩ rhoLo = true) (h2 : URat.leVal rhoLo rhoHi = true) :
    URat.leVal ⟨1, 1⟩ rhoHi = true := by
  unfold URat.valid at hrLo_val
  unfold URat.leVal at h1 h2 ⊢
  have hd : 1 ≤ rhoLo.den := Nat.le_of_ble_eq_true hrLo_val
  have ha : 1 * rhoLo.den ≤ rhoLo.num * 1 := Nat.le_of_ble_eq_true h1
  have hb : rhoLo.num * rhoHi.den ≤ rhoHi.num * rhoLo.den := Nat.le_of_ble_eq_true h2
  have hm : rhoLo.den * rhoHi.den ≤ rhoHi.num * rhoLo.den := by
    calc
      rhoLo.den * rhoHi.den ≤ rhoLo.num * rhoHi.den := Nat.mul_le_mul_right _ (by omega)
      _ ≤ rhoHi.num * rhoLo.den := hb
  rw [Nat.mul_comm rhoHi.num rhoLo.den] at hm
  have hle : rhoHi.den ≤ rhoHi.num := Nat.le_of_mul_le_mul_left hm (by omega : 0 < rhoLo.den)
  exact Nat.ble_eq_true_of_le (by change 1 * rhoHi.den ≤ rhoHi.num * 1; omega)

private theorem rSub1_toReal_eq {rhoHi : URat}
    (hr_val : rhoHi.valid = true) (hr1 : URat.leVal ⟨1, 1⟩ rhoHi = true) :
    (⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩ : URat).toReal = rhoHi.toReal - 1 := by
  have hle : rhoHi.den ≤ rhoHi.num := by
    unfold URat.leVal at hr1
    have h : 1 * rhoHi.den ≤ rhoHi.num * 1 := Nat.le_of_ble_eq_true hr1
    omega
  have hd : 0 < (rhoHi.den : ℝ) := rhoHi.den_pos_of_valid hr_val
  unfold URat.toReal
  change ((rhoHi.num - rhoHi.den : Nat) : ℝ) / (rhoHi.den : ℝ) = _
  rw [Nat.cast_sub hle]
  field_simp [hd.ne']

theorem enclosesOn_evalDeltaLoJet
    {a b c rhoLo R : URat} {uJet qseJet out : Jet2} {mode : ReLoMode}
    (ha_pos : a.pos = true) (hc_pos : c.pos = true)
    (hrLo_val : rhoLo.valid = true) (hR_val : R.valid = true)
    (hu : uJet.EnclosesOn (fun t => c.toReal * t) a.toReal b.toReal)
    (hqse : qseJet.EnclosesOn (fun t => quadSubExpDivCubeReal (c.toReal * t)) a.toReal b.toReal)
    (h : evalDeltaLoJet a b c rhoLo R uJet qseJet mode = some out) :
    out.EnclosesOn (deltaLoReal c rhoLo R mode) a.toReal b.toReal ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal) →
        rhoLo.toReal ≤ thirdAbsoluteMoment P →
        ∀ t ∈ Set.Icc a.toReal b.toReal,
          Real.exp (-(c.toReal * t) ^ 2 / 2) + (c.toReal * t) ^ 3 * deltaLoReal c rhoLo R mode t ≤
            (marginalCharFun P (c.toReal * t)).re := by
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hc_r_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
  cases mode with
  | cos =>
    unfold evalDeltaLoJet at h
    obtain ⟨hupi_b, h⟩ := opt_ite_bind_some h
    cases hcsq : Jet2.cosSubQuadDivCubeChecked a b c with
    | none => rw [hcsq] at h; cases h
    | some csqJet =>
      rw [hcsq] at h
      dsimp (config := { proj := false }) only at h
      rw [Jet2.letForce_eq] at h
      injection h with hout
      subst hout
      have hcsq_enc := Jet2.enclosesOn_cosSubQuadDivCubeChecked hcsq
      refine ⟨Jet2.enclosesOn_add hcsq_enc hqse, fun {P} hP _ _ t ht => ?_⟩
      have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
      have hu_pos : 0 < c.toReal * t := mul_pos hc_r_pos ht_pos
      have huv := hu.mem_v ht
      have hupi : c.toReal * t ≤ Real.pi :=
        huv.2.trans (((SInt.ble_iff_toReal_le _ _).mp hupi_b).trans DInterval.mem_pi.1)
      dsimp only [deltaLoReal]
      unfold cosSubQuadDivCubeReal quadSubExpDivCubeReal
      have hid :
          Real.exp (-(c.toReal * t) ^ 2 / 2) +
              (c.toReal * t) ^ 3 *
                ((Real.cos (c.toReal * t) - (1 - (c.toReal * t) ^ 2 / 2)) / (c.toReal * t) ^ 3 +
                  (1 - (c.toReal * t) ^ 2 / 2 - Real.exp (-(c.toReal * t) ^ 2 / 2)) /
                    (c.toReal * t) ^ 3) =
            Real.cos (c.toReal * t) := by
        field_simp [hu_pos.ne']
        ring
      rw [hid]
      exact hP.re_marginalCharFun_ge_cos ⟨hu_pos.le, hupi⟩
  | poly6 =>
    unfold evalDeltaLoJet at h
    dsimp (config := { proj := false }) only [Jet2.letForce_eq] at h
    obtain ⟨hru30, rfl⟩ := opt_ite_some h
    have hrSq := DInterval.mem_sq (DInterval.mem_ofURat hR_val)
    have hrhoSq := DInterval.mem_sq (DInterval.mem_ofURat hrLo_val)
    have hu2 := Jet2.enclosesOn_sq hu
    have hru2 := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hrSq _ _) hu2
    have hfac := Jet2.enclosesOn_sub
      (Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) _ _)
      (Jet2.enclosesOn_divNat hru2 (by decide : 1 ≤ 30))
    have hterm := Jet2.enclosesOn_divNat
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hrhoSq _ _) (Jet2.enclosesOn_mul hu hfac))
      (by decide : 1 ≤ 24)
    have henc := Jet2.enclosesOn_add hqse hterm
    have hfn :
        (fun t => quadSubExpDivCubeReal (c.toReal * t) +
            rhoLo.toReal ^ 2 *
              (c.toReal * t * (1 - R.toReal ^ 2 * (c.toReal * t) ^ 2 / (30 : Nat))) / (24 : Nat)) =
          deltaLoReal c rhoLo R .poly6 := by
      ext t; unfold deltaLoReal; norm_num
    rw [hfn] at henc
    refine ⟨henc, fun {P} hP hsupp hρ_lo t ht => ?_⟩
    have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    have hu_pos : 0 < c.toReal * t := mul_pos hc_r_pos ht_pos
    have hru_v := hru2.mem_v ht
    have hru_le30 : R.toReal ^ 2 * (c.toReal * t) ^ 2 ≤ 30 := by
      have hb := (SInt.ble_iff_toReal_le _ (DInterval.ofNat 30).lo).mp hru30
      rw [DInterval.toReal_ofNat_lo] at hb
      exact hru_v.2.trans (hb.trans (by norm_num))
    have hsex := hP.re_marginalCharFun_ge_sextic hsupp rhoLo.toReal_nonneg hρ_lo hru_le30
    dsimp only [deltaLoReal]
    unfold quadSubExpDivCubeReal
    set u := c.toReal * t
    have hid :
        Real.exp (-u ^ 2 / 2) +
            u ^ 3 * ((1 - u ^ 2 / 2 - Real.exp (-u ^ 2 / 2)) / u ^ 3 +
              rhoLo.toReal ^ 2 * (u * (1 - R.toReal ^ 2 * u ^ 2 / 30)) / 24) =
          1 - u ^ 2 / 2 + rhoLo.toReal ^ 2 * u ^ 4 * (1 - R.toReal ^ 2 * u ^ 2 / 30) / 24 := by
      field_simp [hu_pos.ne']
      ring
    rwa [hid]

theorem enclosesOn_evalDeltaHiJet
    {a b c rhoHi : URat} {m4Pt : DInterval} {m4Val : ℝ} {uJet qseJet out : Jet2} {mode : ReHiMode}
    (ha_pos : a.pos = true) (hc_pos : c.pos = true)
    (hrHi_val : rhoHi.valid = true) (hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hm4 : m4Pt.mem m4Val)
    (hu : uJet.EnclosesOn (fun t => c.toReal * t) a.toReal b.toReal)
    (hqse : qseJet.EnclosesOn (fun t => quadSubExpDivCubeReal (c.toReal * t)) a.toReal b.toReal)
    (h : evalDeltaHiJet a b c rhoHi m4Pt uJet qseJet mode = some out) :
    out.EnclosesOn (deltaHiReal c rhoHi m4Val mode) a.toReal b.toReal ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        fourthMoment P ≤ m4Val →
        ∀ t ∈ Set.Icc a.toReal b.toReal,
          (marginalCharFun P (c.toReal * t)).re ≤
            Real.exp (-(c.toReal * t) ^ 2 / 2) + (c.toReal * t) ^ 3 * deltaHiReal c rhoHi m4Val mode t := by
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hc_r_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
  cases mode with
  | cosAdd =>
    unfold evalDeltaHiJet at h
    obtain ⟨hupi_b, h⟩ := opt_ite_bind_some h
    cases hcsq : Jet2.cosSubQuadDivCubeChecked a b c with
    | none => rw [hcsq] at h; cases h
    | some csqJet =>
      rw [hcsq] at h
      dsimp (config := { proj := false }) only at h
      rw [Jet2.letForce_eq] at h
      injection h with hout
      subst hout
      have hcsq_enc := Jet2.enclosesOn_cosSubQuadDivCubeChecked hcsq
      have hrSub1 := rSub1_toReal_eq hrHi_val hrHi1
      have hd6 :
          (DInterval.divNat (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6).mem
            ((rhoHi.toReal - 1) / 6) := by
        simpa using DInterval.mem_divNat (hrSub1 ▸ DInterval.mem_ofURat hrHi_val)
          (by decide : 1 ≤ 6)
      have henc := Jet2.enclosesOn_add (Jet2.enclosesOn_add hcsq_enc hqse)
        (Jet2.enclosesOn_const hd6 _ _)
      refine ⟨henc, fun {P} hP _ hr _ t ht => ?_⟩
      have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
      have hu_pos : 0 < c.toReal * t := mul_pos hc_r_pos ht_pos
      have huv := hu.mem_v ht
      have hupi : c.toReal * t ≤ Real.pi :=
        huv.2.trans (((SInt.ble_iff_toReal_le _ _).mp hupi_b).trans DInterval.mem_pi.1)
      dsimp only [deltaHiReal]
      unfold cosSubQuadDivCubeReal quadSubExpDivCubeReal
      set u := c.toReal * t
      have hid :
          Real.exp (-u ^ 2 / 2) +
              u ^ 3 * ((Real.cos u - (1 - u ^ 2 / 2)) / u ^ 3 +
                (1 - u ^ 2 / 2 - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (rhoHi.toReal - 1) / 6) =
            Real.cos u + (rhoHi.toReal - 1) * u ^ 3 / 6 := by
        field_simp [hu_pos.ne']
        ring
      rw [hid]
      exact (hP.re_marginalCharFun_mem_Icc ⟨hu_pos.le, hupi⟩ hr).2
  | poly4 =>
    unfold evalDeltaHiJet at h
    rw [Jet2.letForce_eq] at h
    injection h with hout
    subst hout
    have hterm := Jet2.enclosesOn_divNat
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hm4 _ _) hu) (by decide : 1 ≤ 24)
    have henc := Jet2.enclosesOn_add hqse hterm
    have hfn :
        (fun t => quadSubExpDivCubeReal (c.toReal * t) + m4Val * (c.toReal * t) / (24 : Nat)) =
          deltaHiReal c rhoHi m4Val .poly4 := by
      ext t; unfold deltaHiReal; norm_num
    rw [hfn] at henc
    refine ⟨henc, fun {P} hP h4 _ hm4_le t ht => ?_⟩
    have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
    have hu_pos : 0 < c.toReal * t := mul_pos hc_r_pos ht_pos
    dsimp only [deltaHiReal]
    unfold quadSubExpDivCubeReal
    set u := c.toReal * t
    have hid :
        Real.exp (-u ^ 2 / 2) +
            u ^ 3 * ((1 - u ^ 2 / 2 - Real.exp (-u ^ 2 / 2)) / u ^ 3 + m4Val * u / 24) =
          1 - u ^ 2 / 2 + m4Val * u ^ 4 / 24 := by
      field_simp [hu_pos.ne']
      ring
    rw [hid]
    exact hP.re_marginalCharFun_le_quartic h4 hm4_le u

private theorem enclosesOn_evalReLoJet
    {a b c rhoLo R : URat} {uJet out : Jet2} {mode : ReLoMode}
    (ha_val : a.valid = true) (hc_val : c.valid = true)
    (hrLo_val : rhoLo.valid = true) (hR_val : R.valid = true)
    (hu : uJet.EnclosesOn (fun t => c.toReal * t) a.toReal b.toReal)
    (h : evalReLoJet c rhoLo R uJet mode = some out) :
    out.EnclosesOn (reLoReal c rhoLo R mode) a.toReal b.toReal ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal) →
        rhoLo.toReal ≤ thirdAbsoluteMoment P →
        ∀ t ∈ Set.Icc a.toReal b.toReal,
          reLoReal c rhoLo R mode t ≤ (marginalCharFun P (c.toReal * t)).re := by
  have _ := ha_val
  have _ := hc_val
  cases mode with
  | cos =>
    unfold evalReLoJet at h
    obtain ⟨hupi_b, h⟩ := opt_ite_bind_some h
    cases hsc : Jet2.sinCosChecked uJet with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨_, co⟩
      rw [hsc] at h
      injection h with hout
      subst hout
      obtain ⟨_, hco⟩ := Jet2.enclosesOn_sinCosChecked hsc hu
      refine ⟨hco, fun {P} hP _ _ t ht => ?_⟩
      have hu0 : 0 ≤ c.toReal * t := mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
      have hupi : c.toReal * t ≤ Real.pi :=
        (hu.mem_v ht).2.trans (((SInt.ble_iff_toReal_le _ _).mp hupi_b).trans DInterval.mem_pi.1)
      exact hP.re_marginalCharFun_ge_cos ⟨hu0, hupi⟩
  | poly6 =>
    unfold evalReLoJet at h
    dsimp (config := { proj := false }) only [Jet2.letForce_eq] at h
    obtain ⟨hru30, rfl⟩ := opt_ite_some h
    have hrSq := DInterval.mem_sq (DInterval.mem_ofURat hR_val)
    have hrhoSq := DInterval.mem_sq (DInterval.mem_ofURat hrLo_val)
    have hone := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a.toReal b.toReal
    have hu2 := Jet2.enclosesOn_sq hu
    have hu4 : (Jet2.sq (Jet2.sq uJet)).EnclosesOn (fun t => (c.toReal * t) ^ 4) a.toReal b.toReal := by
      have h4 := Jet2.enclosesOn_sq hu2
      have hfn : (fun t => ((c.toReal * t) ^ 2) ^ 2) = fun t => (c.toReal * t) ^ 4 :=
        funext fun t => by ring
      rwa [hfn] at h4
    have hru2 := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hrSq _ _) hu2
    have hfac := Jet2.enclosesOn_sub hone (Jet2.enclosesOn_divNat hru2 (by decide : 1 ≤ 30))
    have hterm := Jet2.enclosesOn_divNat
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hrhoSq _ _) (Jet2.enclosesOn_mul hu4 hfac))
      (by decide : 1 ≤ 24)
    have henc := Jet2.enclosesOn_add
      (Jet2.enclosesOn_sub hone (Jet2.enclosesOn_divNat hu2 (by decide : 1 ≤ 2))) hterm
    have hfn :
        (fun t => (1 - (c.toReal * t) ^ 2 / (2 : Nat)) +
            rhoLo.toReal ^ 2 *
              ((c.toReal * t) ^ 4 * (1 - R.toReal ^ 2 * (c.toReal * t) ^ 2 / (30 : Nat))) /
                (24 : Nat)) =
          reLoReal c rhoLo R .poly6 := by
      ext t; unfold reLoReal; norm_num
    rw [hfn] at henc
    refine ⟨henc, fun {P} hP hsupp hρ_lo t ht => ?_⟩
    have hru_le30 : R.toReal ^ 2 * (c.toReal * t) ^ 2 ≤ 30 := by
      have hb := (SInt.ble_iff_toReal_le _ (DInterval.ofNat 30).lo).mp hru30
      rw [DInterval.toReal_ofNat_lo] at hb
      exact (hru2.mem_v ht).2.trans (hb.trans (by norm_num))
    have hsex := hP.re_marginalCharFun_ge_sextic hsupp rhoLo.toReal_nonneg hρ_lo hru_le30
    dsimp only [reLoReal]
    linarith [show rhoLo.toReal ^ 2 * ((c.toReal * t) ^ 4 * (1 - R.toReal ^ 2 * (c.toReal * t) ^ 2 / 30)) / 24 =
      rhoLo.toReal ^ 2 * (c.toReal * t) ^ 4 * (1 - R.toReal ^ 2 * (c.toReal * t) ^ 2 / 30) / 24 by ring]

private theorem enclosesOn_evalReHiJet
    {a b c rhoHi : URat} {m4Pt : DInterval} {m4Val : ℝ} {uJet out : Jet2} {mode : ReHiMode}
    (hrHi_val : rhoHi.valid = true) (hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hm4 : m4Pt.mem m4Val)
    (hu : uJet.EnclosesOn (fun t => c.toReal * t) a.toReal b.toReal)
    (h : evalReHiJet rhoHi m4Pt uJet mode = some out) :
    out.EnclosesOn (reHiReal c rhoHi m4Val mode) a.toReal b.toReal ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) →
        thirdAbsoluteMoment P ≤ rhoHi.toReal →
        fourthMoment P ≤ m4Val →
        ∀ t ∈ Set.Icc a.toReal b.toReal,
          (marginalCharFun P (c.toReal * t)).re ≤ reHiReal c rhoHi m4Val mode t := by
  cases mode with
  | cosAdd =>
    unfold evalReHiJet at h
    obtain ⟨hupi_b, h⟩ := opt_ite_bind_some h
    cases hsc : Jet2.sinCosChecked uJet with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨_, co⟩
      rw [hsc] at h
      dsimp (config := { proj := false }) only at h
      rw [Jet2.letForce_eq] at h
      injection h with hout
      subst hout
      obtain ⟨_, hco⟩ := Jet2.enclosesOn_sinCosChecked hsc hu
      have hrSub1 := rSub1_toReal_eq hrHi_val hrHi1
      have hd6 :
          (DInterval.divNat (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩) 6).mem
            ((rhoHi.toReal - 1) / 6) := by
        simpa using DInterval.mem_divNat (hrSub1 ▸ DInterval.mem_ofURat hrHi_val)
          (by decide : 1 ≤ 6)
      have hinc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hd6 _ _) (Jet2.enclosesOn_pow hu 3)
      refine ⟨Jet2.enclosesOn_add hco hinc, fun {P} hP _ hr _ t ht => ?_⟩
      have hu0 : 0 ≤ c.toReal * t := mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
      have hupi : c.toReal * t ≤ Real.pi :=
        (hu.mem_v ht).2.trans (((SInt.ble_iff_toReal_le _ _).mp hupi_b).trans DInterval.mem_pi.1)
      have hbd := (hP.re_marginalCharFun_mem_Icc ⟨hu0, hupi⟩ hr).2
      dsimp only [reHiReal]
      linarith [show (rhoHi.toReal - 1) * (c.toReal * t) ^ 3 / 6 =
        (rhoHi.toReal - 1) / 6 * (c.toReal * t) ^ 3 by ring]
  | poly4 =>
    unfold evalReHiJet at h
    rw [Jet2.letForce_eq] at h
    injection h with hout
    subst hout
    have hone := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a.toReal b.toReal
    have hu2 := Jet2.enclosesOn_sq hu
    have hu4 : (Jet2.sq (Jet2.sq uJet)).EnclosesOn (fun t => (c.toReal * t) ^ 4) a.toReal b.toReal := by
      have h4 := Jet2.enclosesOn_sq hu2
      have hfn : (fun t => ((c.toReal * t) ^ 2) ^ 2) = fun t => (c.toReal * t) ^ 4 :=
        funext fun t => by ring
      rwa [hfn] at h4
    have hterm := Jet2.enclosesOn_divNat
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hm4 _ _) hu4) (by decide : 1 ≤ 24)
    have henc := Jet2.enclosesOn_add
      (Jet2.enclosesOn_sub hone (Jet2.enclosesOn_divNat hu2 (by decide : 1 ≤ 2))) hterm
    have hfn :
        (fun t => (1 - (c.toReal * t) ^ 2 / (2 : Nat)) +
            m4Val * (c.toReal * t) ^ 4 / (24 : Nat)) =
          reHiReal c rhoHi m4Val .poly4 := by
      ext t; unfold reHiReal; norm_num
    rw [hfn] at henc
    refine ⟨henc, fun {P} hP h4 _ hm4_le t _ => ?_⟩
    exact hP.re_marginalCharFun_le_quartic h4 hm4_le (c.toReal * t)

private theorem sqChoice_sound {aJ bJ outJ : Jet2} {signI : DInterval}
    {choice : SqChoiceMode} {fA fB : ℝ → ℝ} {L R : ℝ}
    (h : evalSqChoiceChecked aJ bJ signI choice = some outJ)
    (ha : aJ.EnclosesOn fA L R) (hb : bJ.EnclosesOn fB L R) :
    choice.valid = true ∧
      outJ.EnclosesOn (fun t => sqChoiceReal choice (fA t) (fB t)) L R ∧
      (∀ t ∈ Set.Icc L R, signI.mem (fA t + fB t) →
        ∀ x ∈ Set.Icc (fA t) (fB t), x ^ 2 ≤ sqChoiceReal choice (fA t) (fB t)) := by
  cases choice with
  | left =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hble, rfl⟩ := opt_ite_some h
    have hhi0 : signI.hi.toReal ≤ 0 := by
      have hb' := (SInt.ble_iff_toReal_le signI.hi SInt.zero).mp hble
      rwa [SInt.toReal_zero] at hb'
    exact ⟨rfl, Jet2.enclosesOn_sq ha,
      fun t _ hsum x hx => sq_le_of_mem_Icc_of_sum_nonpos hx (hsum.2.trans hhi0)⟩
  | right =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hble, rfl⟩ := opt_ite_some h
    have hlo0 : 0 ≤ signI.lo.toReal := by
      have hb' := (SInt.ble_iff_toReal_le SInt.zero signI.lo).mp hble
      rwa [SInt.toReal_zero] at hb'
    exact ⟨rfl, Jet2.enclosesOn_sq hb,
      fun t _ hsum x hx => sq_le_of_mem_Icc_of_sum_nonneg hx (hlo0.trans hsum.1)⟩
  | const cap =>
    unfold evalSqChoiceChecked at h
    obtain ⟨hcap_val, h⟩ := opt_ite_bind_some h
    dsimp only at h
    obtain ⟨hble, rfl⟩ := opt_ite_some h
    rw [Bool.and_eq_true] at hble
    have hcapI := DInterval.mem_ofURat hcap_val
    refine ⟨hcap_val, Jet2.enclosesOn_const hcapI L R, fun t ht _ x hx => ?_⟩
    have ha_sq := DInterval.mem_sq (ha.mem_v ht)
    have hb_sq := DInterval.mem_sq (hb.mem_v ht)
    have ha_cap : fA t ^ 2 ≤ cap.toReal :=
      ha_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.1).trans hcapI.1)
    have hb_cap : fB t ^ 2 ≤ cap.toReal :=
      hb_sq.2.trans (((SInt.ble_iff_toReal_le _ _).mp hble.2).trans hcapI.1)
    exact sq_le_of_mem_Icc_of_sq_le hx ha_cap hb_cap

private theorem sqChoiceUnchecked_encloses {aJ bJ : Jet2} {choice : SqChoiceMode}
    {fA fB : ℝ → ℝ} {L R : ℝ} (hc : choice.valid = true)
    (ha : aJ.EnclosesOn fA L R) (hb : bJ.EnclosesOn fB L R) :
    (evalSqChoiceUnchecked aJ bJ choice).EnclosesOn
      (fun t => sqChoiceReal choice (fA t) (fB t)) L R := by
  cases choice with
  | left => exact Jet2.enclosesOn_sq ha
  | right => exact Jet2.enclosesOn_sq hb
  | const cap =>
    unfold SqChoiceMode.valid at hc
    exact Jet2.enclosesOn_const (DInterval.mem_ofURat hc) L R

theorem enclosesOn_evalSupportModulusJet
    {checkSqGuard : Bool} {a b rhoLo rhoHi R c : URat}
    {dPt m4Pt jsqPt a0I : DInterval} {dVal m4Val jsqVal : ℝ}
    {mode : SupportModulusMode} {mJet : Jet2}
    (hd : dPt.mem dVal) (hd_pos : 0 < dVal)
    (hm4 : m4Pt.mem m4Val) (hjsq : jsqPt.mem jsqVal) (ha0 : a0I.mem fourierProfileA0)
    (h : evalSupportModulusJet checkSqGuard a b rhoLo rhoHi R c dPt m4Pt jsqPt a0I mode =
      some mJet) :
    mJet.EnclosesOn (supportModulusMajorant rhoLo rhoHi R c dVal m4Val jsqVal mode)
        a.toReal b.toReal ∧
      (checkSqGuard = true →
        ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
          (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal) →
          thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal →
          thirdAbsoluteMoment P + surrogateEta P ≤ dVal →
          fourthMoment P ≤ m4Val →
          (∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) →
          ∀ t ∈ Set.Icc a.toReal b.toReal,
            ‖marginalCharFun P (c.toReal * t)‖ ≤
              supportModulusMajorant rhoLo rhoHi R c dVal m4Val jsqVal mode t) := by
  unfold evalSupportModulusJet at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨ha_val, hb_val⟩, hrLo_val⟩, hrHi_val⟩, hR_val⟩, hc_val⟩, hrLo1⟩, hrLoHi⟩, hmode_val⟩
  have hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true := leVal_one_trans hrLo_val hrLo1 hrLoHi
  have hu_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
  have hone := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) a.toReal b.toReal
  cases mode with
  | one =>
    injection h with hmJet
    rw [← hmJet]
    exact ⟨hone, fun _ {P} _ _ _ _ _ _ t _ => norm_marginalCharFun_le_one P (c.toReal * t)⟩
  | line =>
    dsimp (config := { proj := false }) only at h
    have hkapI : (DInterval.ofURat ⟨62, 625⟩).mem fourierProfileKappa := by
      have hm := DInterval.mem_ofURat (q := ⟨62, 625⟩) (by decide)
      simpa [URat.toReal, fourierProfileKappa] using hm
    have hcoeffI := DInterval.mem_mul (by simpa using DInterval.mem_mulNat 2 hkapI) hd
    have hrad := Jet2.enclosesOn_add
      (Jet2.enclosesOn_sub hone (Jet2.enclosesOn_sq hu_enc))
      (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hcoeffI _ _) (Jet2.enclosesOn_pow hu_enc 3))
    have hsq := Jet2.enclosesOn_sqrtChecked h hrad
    refine ⟨hsq, fun _ {P} hP _ _ hD _ _ t ht => ?_⟩
    have hu0 : 0 ≤ c.toReal * t := mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
    have hbd := hP.norm_marginalCharFun_le_sqrt_line hD hu0
    dsimp only [supportModulusMajorant]
    convert hbd using 2
  | curve =>
    dsimp (config := { proj := false }) only at h
    obtain ⟨hdom, h⟩ := opt_ite_bind_some h
    rw [Bool.and_eq_true] at hdom
    let z := Jet2.mul (Jet2.const dPt) (Jet2.scaleVar a b c)
    have hz_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hd _ _) hu_enc
    cases hsc : Jet2.sinCosChecked z with
    | none => rw [hsc] at h; cases h
    | some sc =>
      rcases sc with ⟨_, cosZ⟩
      rw [hsc] at h
      dsimp (config := { proj := false }) only at h
      obtain ⟨_, hcosZ⟩ := Jet2.enclosesOn_sinCosChecked hsc hz_enc
      have hcoeffI := DInterval.mem_divPos hdom.2
        (by simpa using DInterval.mem_mulNat 2 ha0) (DInterval.mem_sq hd)
      have hrad := Jet2.enclosesOn_sub hone
        (Jet2.enclosesOn_mul (Jet2.enclosesOn_const hcoeffI _ _)
          (Jet2.enclosesOn_sub hone hcosZ))
      have hsq := Jet2.enclosesOn_sqrtChecked h hrad
      refine ⟨hsq, fun hcg {P} hP _ _ hD _ _ t ht => ?_⟩
      subst hcg
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hdom
      have hzv := hz_enc.mem_v ht
      have h4_le : 4 ≤ dVal * (c.toReal * t) := by
        have hb4 := (SInt.ble_iff_toReal_le (DInterval.ofNat 4).lo z.v.lo).mp hdom.1.1
        rw [DInterval.toReal_ofNat_lo] at hb4
        exact (by norm_num : (4 : ℝ) ≤ (4 : Nat)).trans (hb4.trans hzv.1)
      have hle_2pi : dVal * (c.toReal * t) ≤ 2 * Real.pi :=
        hzv.2.trans (((SInt.ble_iff_toReal_le _ _).mp hdom.1.2).trans DInterval.twoPiLoVal_le_two_pi)
      have hu0 : 0 ≤ c.toReal * t := mul_nonneg c.toReal_nonneg (a.toReal_nonneg.trans ht.1)
      have ha0_nn : 0 ≤ fourierProfileA0 := by
        unfold fourierProfileA0 fourierProfileA
        exact div_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one 4))
      have hbound := hP.norm_marginalCharFun_le_sqrt_curve hd_pos hD ha0_nn le_rfl
        hu0 h4_le hle_2pi
      dsimp only [supportModulusMajorant]
      rwa [div_mul_eq_mul_div]
  | coord reLo reHi reSq =>
    dsimp (config := { proj := false }) only at h
    cases hlo : evalReLoJet c rhoLo R (Jet2.scaleVar a b c) reLo with
    | none => rw [hlo] at h; cases h
    | some loJ =>
      cases hhi : evalReHiJet rhoHi m4Pt (Jet2.scaleVar a b c) reHi with
      | none => rw [hlo, hhi] at h; cases h
      | some hiJ =>
        rw [hlo, hhi] at h
        dsimp (config := { proj := false }) only at h
        obtain ⟨hlo_enc, hlo_bd⟩ := enclosesOn_evalReLoJet ha_val hc_val hrLo_val hR_val hu_enc hlo
        obtain ⟨hhi_enc, hhi_bd⟩ := enclosesOn_evalReHiJet hrHi_val hrHi1 hm4 hu_enc hhi
        have hu6_enc :
            (Jet2.sq (Jet2.pow (Jet2.scaleVar a b c) 3)).EnclosesOn
              (fun t => (c.toReal * t) ^ 6) a.toReal b.toReal := by
          have hs3 := Jet2.enclosesOn_sq (Jet2.enclosesOn_pow hu_enc 3)
          have hfn : (fun t => ((c.toReal * t) ^ 3) ^ 2) = fun t => (c.toReal * t) ^ 6 :=
            funext fun t => by ring
          rwa [hfn] at hs3
        have himag_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_const hjsq _ _) hu6_enc
        have hreg_enc := Jet2.enclosesOn_const reg2m40I_mem a.toReal b.toReal
        cases checkSqGuard with
        | false =>
          simp (config := { proj := false }) only [Bool.false_eq_true, ↓reduceIte] at h
          unfold SupportModulusMode.valid at hmode_val
          have hsq_enc := sqChoiceUnchecked_encloses hmode_val hlo_enc hhi_enc
          have hrad_enc := Jet2.enclosesOn_add (Jet2.enclosesOn_add hsq_enc himag_enc) hreg_enc
          exact ⟨Jet2.enclosesOn_sqrtChecked h hrad_enc, fun hcg => by cases hcg⟩
        | true =>
          simp (config := { proj := false }) only [↓reduceIte] at h
          cases hsqc : evalSqChoiceChecked loJ hiJ (DInterval.add loJ.v hiJ.v) reSq with
          | none => rw [hsqc] at h; cases h
          | some reSqJ =>
            rw [hsqc] at h
            dsimp (config := { proj := false }) only at h
            obtain ⟨_, hsq_enc, hsq_bd⟩ := sqChoice_sound hsqc hlo_enc hhi_enc
            have hrad_enc := Jet2.enclosesOn_add (Jet2.enclosesOn_add hsq_enc himag_enc) hreg_enc
            refine ⟨Jet2.enclosesOn_sqrtChecked h hrad_enc,
              fun _ {P} hP hsupp hρ _ hm4_le him t ht => ?_⟩
            have h4 := BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
            have hre_mem :
                (marginalCharFun P (c.toReal * t)).re ∈
                  Set.Icc (reLoReal c rhoLo R reLo t) (reHiReal c rhoHi m4Val reHi t) :=
              ⟨hlo_bd hP hsupp hρ.1 t ht, hhi_bd hP h4 hρ.2 hm4_le t ht⟩
            have hsum_mem := DInterval.mem_add (hlo_enc.mem_v ht) (hhi_enc.mem_v ht)
            have hre_sq := hsq_bd t ht hsum_mem _ hre_mem
            have him_sq := him (c.toReal * t)
            rw [Complex.norm_eq_sqrt_sq_add_sq]
            dsimp only [supportModulusMajorant]
            exact Real.sqrt_le_sqrt (by linarith)


/-! ### 2.4 Two-Corner Quadrature, `geom`, `twoCorner`, and Panel Soundness -/

private theorem sint_false_maxZero_mag_eq (s : SInt) :
    (⟨false, (SInt.maxZero s).mag⟩ : SInt) = SInt.maxZero s := by
  cases s with
  | mk neg mag => cases neg <;> rfl

private theorem width_mags_bounds {width : URat} {a b : ℝ}
    (hab : a ≤ b) (hw_val : width.valid = true) (hw_eq : width.toReal = b - a) :
    let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
    let wSqDiv24HiMag := natDivCeil (scaleCeil (Nat.mul wHiMag wHiMag)) 24
    b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal ∧
      (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal := by
  have hw_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hwI : (DInterval.ofURat width).mem (b - a) := hw_eq ▸ DInterval.mem_ofURat hw_val
  let wHiMag := (SInt.maxZero (DInterval.ofURat width).hi).mag
  have hw_le : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal := by
    rw [sint_false_maxZero_mag_eq, SInt.toReal_maxZero]
    exact hwI.2.trans (le_max_right 0 _)
  have hwI_pos : (⟨SInt.zero, ⟨false, wHiMag⟩⟩ : DInterval).mem (b - a) := by
    dsimp [DInterval.mem]; rw [SInt.toReal_zero]; exact ⟨hw_nn, hw_le⟩
  have hwSq := DInterval.mem_sq hwI_pos
  have hwSqI_pos :
      (⟨SInt.zero, ⟨false, scaleCeil (Nat.mul wHiMag wHiMag)⟩⟩ : DInterval).mem ((b - a) ^ 2) := by
    dsimp [DInterval.mem]; rw [SInt.toReal_zero]; exact ⟨sq_nonneg _, hwSq.2⟩
  have hw24 := DInterval.mem_divNat hwSqI_pos (by decide : 1 ≤ 24)
  have h24_eq : (b - a) ^ 2 / (24 : Nat) = (b - a) ^ 2 / 24 := by norm_num
  rw [h24_eq] at hw24
  exact ⟨hw_le, hw24.2⟩

private theorem midpointAndWidth_bounds {a b : URat}
    (ha_pos : a.pos = true) (hb_val : b.valid = true)
    (hab_lt : URat.ltVal a b = true) (hb_lt1 : URat.ltVal b ⟨1, 1⟩ = true) :
    let mw := midpointAndWidth a b
    mw.1.pos = true ∧ mw.1.valid = true ∧
      URat.ltVal mw.1 ⟨1, 1⟩ = true ∧
      mw.1.toReal = (a.toReal + b.toReal) / 2 ∧
      mw.1.toReal ∈ Set.Icc a.toReal b.toReal ∧
      mw.2.valid = true ∧ mw.2.toReal = b.toReal - a.toReal ∧
      0 < a.toReal ∧ a.toReal < b.toReal ∧ b.toReal < 1 := by
  have ha_val : a.valid = true := a.valid_of_pos ha_pos
  have ha_r_pos : 0 < a.toReal := a.toReal_pos_of_pos ha_pos
  have hab_r : a.toReal < b.toReal := a.toReal_lt_of_ltVal ha_val hb_val hab_lt
  have hb_r_lt1 : b.toReal < 1 := by
    have h := b.toReal_lt_of_ltVal hb_val (by decide) hb_lt1
    simpa [URat.toReal] using h
  unfold URat.pos at ha_pos
  unfold URat.valid at hb_val
  unfold URat.ltVal at hab_lt hb_lt1
  simp only [Bool.and_eq_true, Nat.ble_eq] at ha_pos hb_val hab_lt hb_lt1
  change a.num * b.den + 1 ≤ b.num * a.den at hab_lt
  change b.num * 1 + 1 ≤ 1 * b.den at hb_lt1
  have had_pos : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast (by omega : 0 < a.den)
  have hbd_pos : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast (by omega : 0 < b.den)
  let mid := (midpointAndWidth a b).1
  let width := (midpointAndWidth a b).2
  have hmid_pos : mid.pos = true := by
    dsimp [mid, midpointAndWidth, URat.pos]
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    have h1 : 1 ≤ a.num * b.den := Nat.mul_le_mul ha_pos.1 hb_val
    have h2 : 1 ≤ a.den * b.den := Nat.mul_le_mul ha_pos.2 hb_val
    exact ⟨by change 1 ≤ a.num * b.den + b.num * a.den; omega,
      by change 1 ≤ 2 * (a.den * b.den); omega⟩
  have hmid_val : mid.valid = true := mid.valid_of_pos hmid_pos
  have hmid_lt1 : URat.ltVal mid ⟨1, 1⟩ = true := by
    dsimp [mid, midpointAndWidth, URat.ltVal]
    rw [Nat.ble_eq]
    change (a.num * b.den + b.num * a.den) * 1 + 1 ≤ 1 * (2 * (a.den * b.den))
    have hb_num_lt : b.num < b.den := by omega
    have hbn_ad : b.num * a.den < b.den * a.den :=
      Nat.mul_lt_mul_of_pos_right hb_num_lt (by omega : 0 < a.den)
    have hcomm : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
    omega
  have hmid_eq : mid.toReal = (a.toReal + b.toReal) / 2 := by
    dsimp [mid, midpointAndWidth, URat.toReal]
    push_cast; field_simp [had_pos.ne', hbd_pos.ne']
  have hmid_mem : mid.toReal ∈ Set.Icc a.toReal b.toReal := by
    rw [hmid_eq]; exact ⟨by linarith, by linarith⟩
  have hwidth_val : width.valid = true := by
    dsimp [width, midpointAndWidth, URat.valid]
    rw [Nat.ble_eq]; exact Nat.mul_le_mul ha_pos.2 hb_val
  have hwidth_eq : width.toReal = b.toReal - a.toReal := by
    dsimp [width, midpointAndWidth, URat.toReal]
    have hle_sub : a.num * b.den ≤ b.num * a.den := by omega
    rw [Nat.cast_sub hle_sub]; push_cast; field_simp [had_pos.ne', hbd_pos.ne']
  exact ⟨hmid_pos, hmid_val, hmid_lt1, hmid_eq, hmid_mem,
    hwidth_val, hwidth_eq, ha_r_pos, hab_r, hb_r_lt1⟩

/-- Soundness of `quadTwoCornerUpper`: combines whole-panel Darboux and convex-trapezoid +
second-derivative curvature quadrature (`setIntegral_Ioc_max_le_two_corner_quad`). -/
theorem le_of_quadTwoCornerUpper {full0 full1 mid0 mid1 : Jet2} {width : URat}
    {F₀ F₁ f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_val : width.valid = true) (hw_eq : width.toReal = b - a)
    (hFull0 : full0.EnclosesOn F₀ a b) (hFull1 : full1.EnclosesOn F₁ a b)
    (hMid0 : mid0.EnclosesOn F₀ ((a + b) / 2) ((a + b) / 2))
    (hMid1 : mid1.EnclosesOn F₁ ((a + b) / 2) ((a + b) / 2))
    (hf_int : IntegrableOn f (Set.Ioc a b))
    (hf_le : ∀ t ∈ Set.Icc a b, f t ≤ max (F₀ t) (F₁ t)) :
    (∫ t in Set.Ioc a b, f t) ≤ (quadTwoCornerUpper full0 full1 mid0 mid1 width).toReal := by
  have hmax_cont : ContinuousOn (fun t => max (F₀ t) (F₁ t)) (Set.Icc a b) :=
    ContinuousOn.sup hFull0.continuousOn hFull1.continuousOn
  have hmax_int : IntegrableOn (fun t => max (F₀ t) (F₁ t)) (Set.Ioc a b) :=
    hmax_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : (∫ t in Set.Ioc a b, f t) ≤ ∫ t in Set.Ioc a b, max (F₀ t) (F₁ t) :=
    setIntegral_mono_on hf_int hmax_int measurableSet_Ioc
      fun t ht => hf_le t (Set.Ioc_subset_Icc_self ht)
  have hdarb :
      (∫ t in Set.Ioc a b, f t) ≤
        (darbouxSupUpper (SInt.max full0.v.hi full1.v.hi) width).toReal :=
    le_of_darbouxSupUpper hab hw_val hw_eq hf_int fun t ht => by
      refine (hf_le t ht).trans ?_
      rw [SInt.toReal_max]
      exact max_le_max (hFull0.mem_v ht).2 (hFull1.mem_v ht).2
  rcases hFull0 with ⟨F₀₁, F₀₂, hF₀, hF₀₁, hF₀m⟩
  rcases hFull1 with ⟨F₁₁, F₁₂, hF₁, hF₁₁, hF₁m⟩
  rcases hMid0 with ⟨G₀₁, _, hG₀, _, hG₀m⟩
  rcases hMid1 with ⟨G₁₁, _, hG₁, _, hG₁m⟩
  set t₀ : ℝ := (a + b) / 2
  have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht₀_self : t₀ ∈ Set.Icc t₀ t₀ := ⟨le_rfl, le_rfl⟩
  have hd0_eq : F₀₁ t₀ = G₀₁ t₀ := (hF₀ t₀ ht₀_ab).unique (hG₀ t₀ ht₀_self)
  have hd1_eq : F₁₁ t₀ = G₁₁ t₀ := (hF₁ t₀ ht₀_ab).unique (hG₁ t₀ ht₀_self)
  have hv0 : F₀ t₀ ≤ mid0.v.hi.toReal := (hG₀m t₀ ht₀_self).1.2
  have hv1 : F₁ t₀ ≤ mid1.v.hi.toReal := (hG₁m t₀ ht₀_self).1.2
  have hd0 : F₀₁ t₀ ∈ Set.Icc mid0.d.lo.toReal mid0.d.hi.toReal :=
    hd0_eq ▸ (hG₀m t₀ ht₀_self).2.1
  have hd1 : F₁₁ t₀ ∈ Set.Icc mid1.d.lo.toReal mid1.d.hi.toReal :=
    hd1_eq ▸ (hG₁m t₀ ht₀_self).2.1
  have htc := setIntegral_Ioc_max_le_two_corner_quad hab hF₀ hF₀₁
    (fun t ht => (hF₀m t ht).2.2.2) hF₁ hF₁₁ (fun t ht => (hF₁m t ht).2.2.2)
    hv0 hv1 hd0 hd1
  set w := b - a
  set h := w / 2
  have hw_nn : 0 ≤ w := sub_nonneg.mpr hab
  have hwI : (DInterval.ofURat width).mem w := hw_eq ▸ DInterval.mem_ofURat hw_val
  have hhI : (DInterval.divNat (DInterval.ofURat width) 2).mem h := by
    simpa [h] using DInterval.mem_divNat hwI (by decide : 1 ≤ 2)
  have hv0Pt : (⟨mid0.v.hi, mid0.v.hi⟩ : DInterval).mem mid0.v.hi.toReal := ⟨le_rfl, le_rfl⟩
  have hv1Pt : (⟨mid1.v.hi, mid1.v.hi⟩ : DInterval).mem mid1.v.hi.toReal := ⟨le_rfl, le_rfl⟩
  have hha0 := (DInterval.mem_sub hv0Pt
    (DInterval.mem_mul hhI (⟨le_rfl, le_rfl⟩ : (⟨mid0.d.lo, mid0.d.lo⟩ : DInterval).mem _))).2
  have hha1 := (DInterval.mem_sub hv1Pt
    (DInterval.mem_mul hhI (⟨le_rfl, le_rfl⟩ : (⟨mid1.d.lo, mid1.d.lo⟩ : DInterval).mem _))).2
  have hhb0 := (DInterval.mem_add hv0Pt
    (DInterval.mem_mul hhI (⟨le_rfl, le_rfl⟩ : (⟨mid0.d.hi, mid0.d.hi⟩ : DInterval).mem _))).2
  have hhb1 := (DInterval.mem_add hv1Pt
    (DInterval.mem_mul hhI (⟨le_rfl, le_rfl⟩ : (⟨mid1.d.hi, mid1.d.hi⟩ : DInterval).mem _))).2
  let hm := SInt.max mid0.v.hi mid1.v.hi
  let ha := SInt.max
    (DInterval.sub ⟨mid0.v.hi, mid0.v.hi⟩
      (DInterval.mul (DInterval.divNat (DInterval.ofURat width) 2) ⟨mid0.d.lo, mid0.d.lo⟩)).hi
    (DInterval.sub ⟨mid1.v.hi, mid1.v.hi⟩
      (DInterval.mul (DInterval.divNat (DInterval.ofURat width) 2) ⟨mid1.d.lo, mid1.d.lo⟩)).hi
  let hb := SInt.max
    (DInterval.add ⟨mid0.v.hi, mid0.v.hi⟩
      (DInterval.mul (DInterval.divNat (DInterval.ofURat width) 2) ⟨mid0.d.hi, mid0.d.hi⟩)).hi
    (DInterval.add ⟨mid1.v.hi, mid1.v.hi⟩
      (DInterval.mul (DInterval.divNat (DInterval.ofURat width) 2) ⟨mid1.d.hi, mid1.d.hi⟩)).hi
  let sum4 := SInt.add (SInt.add (SInt.add hm hm) ha) hb
  have hhm_eq : hm.toReal = max mid0.v.hi.toReal mid1.v.hi.toReal := SInt.toReal_max _ _
  have hha_ge :
      max (mid0.v.hi.toReal - h * mid0.d.lo.toReal)
          (mid1.v.hi.toReal - h * mid1.d.lo.toReal) ≤ ha.toReal := by
    dsimp [ha]; rw [SInt.toReal_max]; exact max_le_max hha0 hha1
  have hhb_ge :
      max (mid0.v.hi.toReal + h * mid0.d.hi.toReal)
          (mid1.v.hi.toReal + h * mid1.d.hi.toReal) ≤ hb.toReal := by
    dsimp [hb]; rw [SInt.toReal_max]; exact max_le_max hhb0 hhb1
  have hsum4_ge :
      2 * max mid0.v.hi.toReal mid1.v.hi.toReal +
        max (mid0.v.hi.toReal - h * mid0.d.lo.toReal)
          (mid1.v.hi.toReal - h * mid1.d.lo.toReal) +
        max (mid0.v.hi.toReal + h * mid0.d.hi.toReal)
          (mid1.v.hi.toReal + h * mid1.d.hi.toReal) ≤ sum4.toReal := by
    dsimp [sum4]
    repeat rw [SInt.toReal_add]
    linarith [hhm_eq, hha_ge, hhb_ge]
  have htrap_mem := DInterval.mem_divNat
    (DInterval.mem_mul hwI (⟨le_rfl, le_rfl⟩ : (⟨sum4, sum4⟩ : DInterval).mem sum4.toReal))
    (by decide : 1 ≤ 4)
  have htrap_ge :
      (w / 4) *
        (2 * max mid0.v.hi.toReal mid1.v.hi.toReal +
          max (mid0.v.hi.toReal - h * mid0.d.lo.toReal)
            (mid1.v.hi.toReal - h * mid1.d.lo.toReal) +
          max (mid0.v.hi.toReal + h * mid0.d.hi.toReal)
            (mid1.v.hi.toReal + h * mid1.d.hi.toReal)) ≤
        (DInterval.divNat (DInterval.mul (DInterval.ofURat width) ⟨sum4, sum4⟩) 4).hi.toReal := by
    let S :=
      2 * max mid0.v.hi.toReal mid1.v.hi.toReal +
        max (mid0.v.hi.toReal - h * mid0.d.lo.toReal)
          (mid1.v.hi.toReal - h * mid1.d.lo.toReal) +
        max (mid0.v.hi.toReal + h * mid0.d.hi.toReal)
          (mid1.v.hi.toReal + h * mid1.d.hi.toReal)
    have hmul : w * S ≤ w * sum4.toReal := mul_le_mul_of_nonneg_left hsum4_ge hw_nn
    have hdiv : (w / 4) * S ≤ w * sum4.toReal / (4 : Nat) := by
      have h4 : ((4 : Nat) : ℝ) = 4 := by norm_num
      rw [h4]; linarith
    exact hdiv.trans htrap_mem.2
  let m2Hi := SInt.maxZero (SInt.max full0.dd.hi full1.dd.hi)
  have hm2_mem : (⟨SInt.zero, m2Hi⟩ : DInterval).mem
      (max 0 (max full0.dd.hi.toReal full1.dd.hi.toReal)) := by
    dsimp [DInterval.mem, m2Hi]
    rw [SInt.toReal_zero, SInt.toReal_maxZero, SInt.toReal_max]
    exact ⟨le_max_left 0 _, le_rfl⟩
  have hcurv_mem := DInterval.mem_divNat
    (DInterval.mem_mul hm2_mem (DInterval.mem_pow hwI 3)) (by decide : 1 ≤ 24)
  have hcurv_ge :
      max 0 (max full0.dd.hi.toReal full1.dd.hi.toReal) * w ^ 3 / 24 ≤
        (DInterval.divNat
          (DInterval.mul ⟨SInt.zero, m2Hi⟩ (DInterval.pow (DInterval.ofURat width) 3))
          24).hi.toReal := by
    have h24 : ((24 : Nat) : ℝ) = 24 := by norm_num
    simpa [h24] using hcurv_mem.2
  have hquad :
      (∫ t in Set.Ioc a b, f t) ≤
        (SInt.maxZero
          (SInt.add
            (DInterval.divNat (DInterval.mul (DInterval.ofURat width) ⟨sum4, sum4⟩) 4).hi
            (DInterval.divNat
              (DInterval.mul ⟨SInt.zero, m2Hi⟩ (DInterval.pow (DInterval.ofURat width) 3))
              24).hi)).toReal := by
    rw [SInt.toReal_maxZero, SInt.toReal_add]
    have h1 : (∫ t in Set.Ioc a b, f t) ≤ _ + _ :=
      (hmono.trans htc).trans (add_le_add htrap_ge hcurv_ge)
    exact h1.trans (le_max_right 0 _)
  unfold quadTwoCornerUpper
  dsimp only
  rw [SInt.toReal_min]
  exact le_min hdarb hquad

private theorem geomSum_succ (k : Nat) (m g : ℝ) :
    prawitzGeomSum (k + 1) m g = m * prawitzGeomSum k m g + g ^ k := by
  unfold prawitzGeomSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  have hsum :
      (∑ x ∈ Finset.range k, m ^ (x + 1) * g ^ (k - (x + 1))) =
        m * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show k - (x + 1) = k - 1 - x by omega, pow_succ']
    ring
  rw [hsum, add_comm]

private theorem geomSum_two_mul (k : Nat) (m g : ℝ) :
    prawitzGeomSum (2 * k) m g = (m ^ k + g ^ k) * prawitzGeomSum k m g := by
  by_cases hk0 : k = 0
  · subst hk0; simp [prawitzGeomSum]
  · unfold prawitzGeomSum
    rw [Nat.two_mul k, Finset.sum_range_add]
    have hs1 :
        (∑ x ∈ Finset.range k, m ^ x * g ^ (k + k - 1 - x)) =
          g ^ k * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      rw [show k + k - 1 - x = (k - 1 - x) + k by omega, pow_add]; ring
    have hs2 :
        (∑ x ∈ Finset.range k, m ^ (k + x) * g ^ (k + k - 1 - (k + x))) =
          m ^ k * ∑ x ∈ Finset.range k, m ^ x * g ^ (k - 1 - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show k + k - 1 - (k + x) = k - 1 - x by omega, pow_add]; ring
    rw [hs1, hs2]; ring

private def GPJetEncloses (A : GeomPowJet) (n : Nat) (M G : ℝ → ℝ) (L R : ℝ) : Prop :=
  A.s.EnclosesOn (fun t => prawitzGeomSum n (M t) (G t)) L R ∧
    A.mPow.EnclosesOn (fun t => M t ^ n) L R ∧
    A.gPow.EnclosesOn (fun t => G t ^ n) L R

private theorem gpJet_step {mJ gJ : Jet2} {A : GeomPowJet} {k : Nat} {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R)
    (hA : GPJetEncloses A k M G L R) :
    GPJetEncloses (GeomPowJet.step mJ gJ A) (k + 1) M G L R := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · have hadd := Jet2.enclosesOn_add (Jet2.enclosesOn_mul hmJ hs) hg
    have hfn : (fun t => M t * prawitzGeomSum k (M t) (G t) + G t ^ k) =
        fun t => prawitzGeomSum (k + 1) (M t) (G t) :=
      funext fun t => (geomSum_succ k (M t) (G t)).symm
    rwa [hfn] at hadd
  · have hmul := Jet2.enclosesOn_mul hmJ hm
    have hfn : (fun t => M t * M t ^ k) = fun t => M t ^ (k + 1) := by ext t; ring
    rwa [hfn] at hmul
  · have hmul := Jet2.enclosesOn_mul hgJ hg
    have hfn : (fun t => G t * G t ^ k) = fun t => G t ^ (k + 1) := by ext t; ring
    rwa [hfn] at hmul

private theorem gpJet_double {A : GeomPowJet} {k : Nat} {M G : ℝ → ℝ} {L R : ℝ}
    (hA : GPJetEncloses A k M G L R) :
    GPJetEncloses A.double (2 * k) M G L R := by
  rcases hA with ⟨hs, hm, hg⟩
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Jet2.enclosesOn_mul (Jet2.enclosesOn_add hm hg) hs
    have hfn : (fun t => (M t ^ k + G t ^ k) * prawitzGeomSum k (M t) (G t)) =
        fun t => prawitzGeomSum (2 * k) (M t) (G t) :=
      funext fun t => (geomSum_two_mul k (M t) (G t)).symm
    rwa [hfn] at hmul
  · have hsq := Jet2.enclosesOn_sq hm
    have hfn : (fun t => (M t ^ k) ^ 2) = fun t => M t ^ (2 * k) := by ext t; ring
    rwa [hfn] at hsq
  · have hsq := Jet2.enclosesOn_sq hg
    have hfn : (fun t => (G t ^ k) ^ 2) = fun t => G t ^ (2 * k) := by ext t; ring
    rwa [hfn] at hsq

private theorem gpJetAux_encloses {fuel n : Nat} (hfn : n ≤ fuel)
    {mJ gJ : Jet2} {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R) :
    GPJetEncloses (geomPowJetAux fuel mJ gJ n) n M G L R := by
  have hz : (Jet2.const DInterval.zero).EnclosesOn (fun _ => (0 : ℝ)) L R :=
    Jet2.enclosesOn_const DInterval.mem_zero L R
  have ho : (Jet2.const (DInterval.ofNat 1)).EnclosesOn (fun _ => (1 : ℝ)) L R :=
    Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1) L R
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hfn
    subst hn0; exact ⟨hz, ho, ho⟩
  | succ fuel' ih =>
    unfold geomPowJetAux
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨hz, ho, ho⟩
    · have hb0 : Nat.beq n 0 = false :=
        Bool.eq_false_iff.mpr fun h => hn0 (Nat.eq_of_beq_eq_true h)
      rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        have hs1 : (fun _ : ℝ => (1 : ℝ)) = fun t => prawitzGeomSum 1 (M t) (G t) := by
          ext t; simp [prawitzGeomSum]
        exact ⟨hs1 ▸ ho, by simpa using hmJ, by simpa using hgJ⟩
      · have hb1 : Nat.beq n 1 = false :=
          Bool.eq_false_iff.mpr fun h => hn1 (Nat.eq_of_beq_eq_true h)
        rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv_le : Nat.div n 2 ≤ fuel' := by change n / 2 ≤ fuel'; omega
        have hhalf := gpJet_double (ih hdiv_le)
        by_cases heven : n % 2 = 0
        · have hbe : Nat.beq (Nat.mod n 2) 0 = true := by
            change Nat.beq (n % 2) 0 = true; rw [heven]; rfl
          rw [hbe]; simp only [↓reduceIte]
          have hn_eq : 2 * Nat.div n 2 = n := by change 2 * (n / 2) = n; omega
          rwa [hn_eq] at hhalf
        · have hbo : Nat.beq (Nat.mod n 2) 0 = false :=
            Bool.eq_false_iff.mpr fun h => heven (Nat.eq_of_beq_eq_true h)
          rw [hbo]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep := gpJet_step hmJ hgJ hhalf
          have hn_eq : 2 * Nat.div n 2 + 1 = n := by change 2 * (n / 2) + 1 = n; omega
          rwa [hn_eq] at hstep

private theorem gpJet_encloses {mJ gJ : Jet2} {M G : ℝ → ℝ} {L R : ℝ}
    (hmJ : mJ.EnclosesOn M L R) (hgJ : gJ.EnclosesOn G L R) (n : Nat) :
    GPJetEncloses (geomPowJet mJ gJ n) n M G L R :=
  gpJetAux_encloses le_rfl hmJ hgJ

private theorem evalGeomNsAux_sound
    {P : ProbabilityMeasure ℝ} {a b mid c : ℝ} {wHiMag wSqDiv24HiMag : Nat}
    {M K E C : ℝ → ℝ}
    {mFull gFull kFull kErrFull corrFull mMid gMid kMid kErrMid corrMid : Jet2}
    {curN : Nat} {gpF gpM : GeomPowJet} {ns : List Nat}
    (hab_le : a ≤ b) (hmid_eq : mid = (a + b) / 2)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (hmF : mFull.EnclosesOn M a b)
    (hgF : gFull.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b)
    (hkF : kFull.EnclosesOn K a b)
    (hkErrF : kErrFull.EnclosesOn (fun t => K t * E t) a b)
    (hcorrF : corrFull.EnclosesOn C a b)
    (hmM : mMid.EnclosesOn M mid mid)
    (hgM : gMid.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) mid mid)
    (hkM : kMid.EnclosesOn K mid mid)
    (hkErrM : kErrMid.EnclosesOn (fun t => K t * E t) mid mid)
    (hcorrM : corrMid.EnclosesOn C mid mid)
    (hgpF : GPJetEncloses gpF curN M (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b)
    (hgpM : GPJetEncloses gpM curN M (fun t => Real.exp (-(c * t) ^ 2 / 2)) mid mid)
    (hint1 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖)
      (Set.Ioc a b))
    (hint3 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
      (Set.Ioc a b))
    (hk_bd : ∀ t ∈ Set.Icc a b, ‖prawitzKernelK2 t‖ ≤ K t)
    (hcorr_bd : ∀ t ∈ Set.Icc a b,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ C t)
    (hm_bd : ∀ t ∈ Set.Icc a b, ‖marginalCharFun P (c * t)‖ ≤ M t)
    (herr_bd : ∀ t ∈ Set.Icc a b,
      ‖marginalCharFun P (c * t) - (Real.exp (-(c * t) ^ 2 / 2) : ℂ)‖ ≤ E t) :
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc a b, ‖prawitzKernelK2 t‖ *
          ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤
          p.1.toReal ∧
        (∫ t in Set.Ioc a b, ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
          Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns
      (evalGeomNsAux mFull gFull kFull kErrFull corrFull
        mMid gMid kMid kErrMid corrMid wHiMag wSqDiv24HiMag curN gpF gpM ns) := by
  subst hmid_eq
  set t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Icc t₀ t₀ := ⟨le_rfl, le_rfl⟩
  induction ns generalizing curN gpF gpM with
  | nil => exact List.Forall₂.nil
  | cons n rest ih =>
    unfold evalGeomNsAux
    let pair' : GeomPowJet × GeomPowJet :=
      if Nat.beq n curN then (gpF, gpM)
      else if Nat.beq n (Nat.add curN 1) then
        (GeomPowJet.step mFull gFull gpF, GeomPowJet.step mMid gMid gpM)
      else (geomPowJet mFull gFull n, geomPowJet mMid gMid n)
    have hpair' :
        GPJetEncloses pair'.1 n M (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b ∧
          GPJetEncloses pair'.2 n M (fun t => Real.exp (-(c * t) ^ 2 / 2)) t₀ t₀ := by
      dsimp only [pair']
      by_cases h1 : Nat.beq n curN = true
      · rw [h1]; simp only [↓reduceIte]
        have heq := Nat.eq_of_beq_eq_true h1; subst heq; exact ⟨hgpF, hgpM⟩
      · rw [Bool.eq_false_iff.mpr h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : Nat.beq n (Nat.add curN 1) = true
        · rw [h2]; simp only [↓reduceIte]
          have heq : n = curN + 1 := Nat.eq_of_beq_eq_true h2; subst heq
          exact ⟨gpJet_step hmF hgF hgpF, gpJet_step hmM hgM hgpM⟩
        · rw [Bool.eq_false_iff.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨gpJet_encloses hmF hgF n, gpJet_encloses hmM hgM n⟩
    obtain ⟨⟨hsF, hmPowF, hgPowF⟩, ⟨hsM, hmPowM, hgPowM⟩⟩ := hpair'
    refine List.Forall₂.cons ?_ (ih ⟨hsF, hmPowF, hgPowF⟩ ⟨hsM, hmPowM, hgPowM⟩)
    have huGeom := le_of_quadMulUpper hab_le hw hw24 hkErrF hsF
      (DInterval.mem_mul (hkErrM.mem_v ht₀) (hsM.mem_v ht₀)) (hint1 n) fun t ht => by
        have hdiff := norm_marginalCharFun_mul_pow_sub_exp_le_geom P n c t (hm_bd t ht) (herr_bd t ht)
        change _ ≤ E t * prawitzGeomSum n (M t) (Real.exp (-(c * t) ^ 2 / 2)) at hdiff
        have hmul := mul_le_mul (hk_bd t ht) hdiff (norm_nonneg _)
          ((norm_nonneg _).trans (hk_bd t ht))
        linarith
    have huTri := le_of_quadMulUpper hab_le hw hw24 hkF (Jet2.enclosesOn_add hmPowF hgPowF)
      (DInterval.mem_mul (hkM.mem_v ht₀)
        (DInterval.mem_add (hmPowM.mem_v ht₀) (hgPowM.mem_v ht₀))) (hint1 n) fun t ht => by
        have hdiff := norm_marginalCharFun_mul_pow_sub_exp_le_triangle P n c t (hm_bd t ht)
        exact mul_le_mul (hk_bd t ht) hdiff (norm_nonneg _)
          ((norm_nonneg _).trans (hk_bd t ht))
    have huNorm := le_of_quadMulUpper hab_le hw hw24 hcorrF hgPowF
      (DInterval.mem_mul (hcorrM.mem_v ht₀) (hgPowM.mem_v ht₀)) (hint3 n) fun t ht => by
        have hexp : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) =
            Real.exp (-(c * t) ^ 2 / 2) ^ n := by
          rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (hcorr_bd t ht) (by positivity)
    rw [SInt.toReal_min]
    exact ⟨le_min huGeom huTri, huNorm⟩

private def TCPairEncloses (q : Jet2 × Jet2) (k : Nat)
    (X Y G D : ℝ → ℝ) (y0 : ℝ) (L R : ℝ) : Prop :=
  q.1.EnclosesOn (fun t => (twoCornerQPair k (X t) (Y t) (G t) (D t) y0).1) L R ∧
    q.2.EnclosesOn (fun t => (twoCornerQPair k (X t) (Y t) (G t) (D t) y0).2) L R

private def TCStateValid (st : TwoCornerStepState)
    (X0 X1 Y G D0 D1 : ℝ → ℝ) (y0 a b mid : ℝ) : Prop :=
  TCPairEncloses st.q0F st.k X0 Y G D0 y0 a b ∧
    TCPairEncloses st.q1F st.k X1 Y G D1 y0 a b ∧
    st.gPowF.EnclosesOn (fun t => G t ^ st.k) a b ∧
    TCPairEncloses st.q0M st.k X0 Y G D0 y0 mid mid ∧
    TCPairEncloses st.q1M st.k X1 Y G D1 y0 mid mid ∧
    st.gPowM.EnclosesOn (fun t => G t ^ st.k) mid mid

private theorem stepTwoCornerPairJet_encloses
    {qR qI xJ yJ gPowJ dJ y0J : Jet2} {k : Nat}
    {X Y G D : ℝ → ℝ} {y0 L R : ℝ}
    (hq : TCPairEncloses (qR, qI) k X Y G D y0 L R)
    (hx : xJ.EnclosesOn X L R) (hy : yJ.EnclosesOn Y L R)
    (hg : gPowJ.EnclosesOn (fun t => G t ^ k) L R)
    (hd : dJ.EnclosesOn D L R) (hy0 : y0J.EnclosesOn (fun _ => y0) L R) :
    TCPairEncloses (stepTwoCornerPairJet qR qI xJ yJ gPowJ dJ y0J) (k + 1) X Y G D y0 L R := by
  unfold stepTwoCornerPairJet TCPairEncloses twoCornerQPair
  exact ⟨Jet2.enclosesOn_add (Jet2.enclosesOn_sub
      (Jet2.enclosesOn_mul hq.1 hx) (Jet2.enclosesOn_mul hq.2 hy))
      (Jet2.enclosesOn_mul hg hd),
    Jet2.enclosesOn_add (Jet2.enclosesOn_add
      (Jet2.enclosesOn_mul hq.1 hy) (Jet2.enclosesOn_mul hq.2 hx))
      (Jet2.enclosesOn_mul hg hy0)⟩

private theorem advanceTwoCornerState_valid
    {x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J : Jet2}
    {X0 X1 Y G D0 D1 : ℝ → ℝ} {y0 a b mid : ℝ}
    (hx0F : x0F.EnclosesOn X0 a b) (hx1F : x1F.EnclosesOn X1 a b)
    (hyF : yF.EnclosesOn Y a b) (hgF : gF.EnclosesOn G a b)
    (hd0F : d0F.EnclosesOn D0 a b) (hd1F : d1F.EnclosesOn D1 a b)
    (hx0M : x0M.EnclosesOn X0 mid mid) (hx1M : x1M.EnclosesOn X1 mid mid)
    (hyM : yM.EnclosesOn Y mid mid) (hgM : gM.EnclosesOn G mid mid)
    (hd0M : d0M.EnclosesOn D0 mid mid) (hd1M : d1M.EnclosesOn D1 mid mid)
    (hy0F : y0J.EnclosesOn (fun _ => y0) a b)
    (hy0M : y0J.EnclosesOn (fun _ => y0) mid mid)
    (steps : Nat) {st : TwoCornerStepState}
    (hst : TCStateValid st X0 X1 Y G D0 D1 y0 a b mid) :
    let st' := advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J steps st
    st'.k = st.k + steps ∧ TCStateValid st' X0 X1 Y G D0 D1 y0 a b mid := by
  induction steps generalizing st with
  | zero =>
    unfold advanceTwoCornerState
    exact ⟨(Nat.add_zero st.k).symm, hst⟩
  | succ s ih =>
    unfold advanceTwoCornerState
    rcases hst with ⟨hq0F, hq1F, hgpF, hq0M, hq1M, hgpM⟩
    have hgpF1 : (Jet2.mul st.gPowF gF).EnclosesOn (fun t => G t ^ (st.k + 1)) a b := by
      have hm := Jet2.enclosesOn_mul hgpF hgF
      have hfn : (fun t => G t ^ st.k * G t) = fun t => G t ^ (st.k + 1) :=
        funext fun t => (pow_succ (G t) st.k).symm
      rwa [hfn] at hm
    have hgpM1 : (Jet2.mul st.gPowM gM).EnclosesOn (fun t => G t ^ (st.k + 1)) mid mid := by
      have hm := Jet2.enclosesOn_mul hgpM hgM
      have hfn : (fun t => G t ^ st.k * G t) = fun t => G t ^ (st.k + 1) :=
        funext fun t => (pow_succ (G t) st.k).symm
      rwa [hfn] at hm
    have hst1 : TCStateValid
        ⟨Nat.add st.k 1,
         stepTwoCornerPairJet st.q0F.1 st.q0F.2 x0F yF st.gPowF d0F y0J,
         stepTwoCornerPairJet st.q1F.1 st.q1F.2 x1F yF st.gPowF d1F y0J,
         Jet2.mul st.gPowF gF,
         stepTwoCornerPairJet st.q0M.1 st.q0M.2 x0M yM st.gPowM d0M y0J,
         stepTwoCornerPairJet st.q1M.1 st.q1M.2 x1M yM st.gPowM d1M y0J,
         Jet2.mul st.gPowM gM⟩ X0 X1 Y G D0 D1 y0 a b mid :=
      ⟨stepTwoCornerPairJet_encloses hq0F hx0F hyF hgpF hd0F hy0F,
       stepTwoCornerPairJet_encloses hq1F hx1F hyF hgpF hd1F hy0F,
       hgpF1,
       stepTwoCornerPairJet_encloses hq0M hx0M hyM hgpM hd0M hy0M,
       stepTwoCornerPairJet_encloses hq1M hx1M hyM hgpM hd1M hy0M,
       hgpM1⟩
    obtain ⟨hk, hv⟩ := ih hst1
    dsimp only at hk hv ⊢
    exact ⟨by change _ = (st.k + 1) + s at hk; omega, hv⟩

private theorem evalTwoCornerNsAux_sound
    {P : ProbabilityMeasure ℝ} {a b mid c y0 : ℝ} {width : URat}
    {wHiMag wSqDiv24HiMag : Nat} {K C D0 D1 : ℝ → ℝ}
    {kFull corrFull u3F x0F x1F yF gF d0F d1F : Jet2}
    {kMid corrMid u3M x0M x1M yM gM d0M d1M y0J : Jet2}
    {st0 st : TwoCornerStepState} {ns : List Nat} {vals : List (SInt × SInt)}
    (hab_le : a ≤ b) (hmid_eq : mid = (a + b) / 2)
    (hw_val : width.valid = true) (hw_eq : width.toReal = b - a)
    (hw : b - a ≤ (⟨false, wHiMag⟩ : SInt).toReal)
    (hw24 : (b - a) ^ 2 / 24 ≤ (⟨false, wSqDiv24HiMag⟩ : SInt).toReal)
    (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hy0_nn : 0 ≤ y0)
    (hkF : kFull.EnclosesOn K a b) (hcF : corrFull.EnclosesOn C a b)
    (hu3F : u3F.EnclosesOn (fun t => (c * t) ^ 3) a b)
    (hx0F : x0F.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t) a b)
    (hx1F : x1F.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t) a b)
    (hyF : yF.EnclosesOn (fun t => (c * t) ^ 3 * y0) a b)
    (hgF : gF.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) a b)
    (hd0F : d0F.EnclosesOn D0 a b) (hd1F : d1F.EnclosesOn D1 a b)
    (hkM : kMid.EnclosesOn K mid mid) (hcM : corrMid.EnclosesOn C mid mid)
    (hu3M : u3M.EnclosesOn (fun t => (c * t) ^ 3) mid mid)
    (hx0M : x0M.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t) mid mid)
    (hx1M : x1M.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t) mid mid)
    (hyM : yM.EnclosesOn (fun t => (c * t) ^ 3 * y0) mid mid)
    (hgM : gM.EnclosesOn (fun t => Real.exp (-(c * t) ^ 2 / 2)) mid mid)
    (hd0M : d0M.EnclosesOn D0 mid mid) (hd1M : d1M.EnclosesOn D1 mid mid)
    (hy0F : y0J.EnclosesOn (fun _ => y0) a b)
    (hy0M : y0J.EnclosesOn (fun _ => y0) mid mid)
    (hx0_posG : x0F.v.posGuard = true)
    (hst0_k : st0.k = 0)
    (hst0 : TCStateValid st0
      (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t)
      (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t)
      (fun t => (c * t) ^ 3 * y0) (fun t => Real.exp (-(c * t) ^ 2 / 2)) D0 D1 y0 a b mid)
    (hst : TCStateValid st
      (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t)
      (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t)
      (fun t => (c * t) ^ 3 * y0) (fun t => Real.exp (-(c * t) ^ 2 / 2)) D0 D1 y0 a b mid)
    (hint1 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖)
      (Set.Ioc a b))
    (hint3 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
      (Set.Ioc a b))
    (hk_bd : ∀ t ∈ Set.Icc a b, ‖prawitzKernelK2 t‖ ≤ K t)
    (hc_bd : ∀ t ∈ Set.Icc a b,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ C t)
    (hre_bd : ∀ t ∈ Set.Icc a b,
      (marginalCharFun P (c * t)).re ∈
        Set.Icc (Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t)
          (Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t))
    (him_bd : ∀ t ∈ Set.Icc a b, |(marginalCharFun P (c * t)).im| ≤ (c * t) ^ 3 * y0)
    (heval : evalTwoCornerNsAux kFull corrFull u3F x0F x1F yF gF d0F d1F
      kMid corrMid u3M x0M x1M yM gM d0M d1M y0J
      width wHiMag wSqDiv24HiMag st0 st ns = some vals) :
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc a b, ‖prawitzKernelK2 t‖ *
          ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤
          p.1.toReal ∧
        (∫ t in Set.Ioc a b, ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
          Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns vals := by
  induction ns generalizing st vals with
  | nil =>
    unfold evalTwoCornerNsAux at heval
    injection heval with hv; subst hv; exact List.Forall₂.nil
  | cons n rest ih =>
    unfold evalTwoCornerNsAux at heval
    obtain ⟨hn2_b, heval⟩ := opt_ite_bind_some heval
    have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
    dsimp (config := { proj := false }) only at heval
    obtain ⟨hgates, heval⟩ := opt_ite_bind_some heval
    rw [Bool.and_eq_true] at hgates
    let stN :=
      if Nat.ble st.k n then
        advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J
          (Nat.sub n st.k) st
      else
        advanceTwoCornerState x0F x1F yF gF d0F d1F x0M x1M yM gM d0M d1M y0J n st0
    have hstN : stN.k = n ∧ TCStateValid stN
        (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t)
        (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t)
        (fun t => (c * t) ^ 3 * y0) (fun t => Real.exp (-(c * t) ^ 2 / 2)) D0 D1 y0 a b mid := by
      dsimp only [stN]
      by_cases hkn : Nat.ble st.k n = true
      · rw [hkn]; simp only [↓reduceIte]
        have hle := Nat.le_of_ble_eq_true hkn
        obtain ⟨hk_eq, hv⟩ := advanceTwoCornerState_valid
          hx0F hx1F hyF hgF hd0F hd1F hx0M hx1M hyM hgM hd0M hd1M hy0F hy0M
          (Nat.sub n st.k) hst
        exact ⟨by change _ = st.k + (n - st.k) at hk_eq; omega, hv⟩
      · rw [Bool.eq_false_iff.mpr hkn]; simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hk_eq, hv⟩ := advanceTwoCornerState_valid
          hx0F hx1F hyF hgF hd0F hd1F hx0M hx1M hyM hgM hd0M hd1M hy0F hy0M n hst0
        rw [hst0_k, Nat.zero_add] at hk_eq
        exact ⟨hk_eq, hv⟩
    obtain ⟨hstN_k, hq0F, hq1F, hgpF, hq0M, hq1M, hgpM⟩ := hstN
    rw [hstN_k] at hq0F hq1F hgpF hq0M hq1M hgpM
    change (
      match Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q0F.1) (Jet2.sq stN.q0F.2)) (Jet2.const reg2m40I)) with
      | none => none
      | some s0F =>
      match Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q1F.1) (Jet2.sq stN.q1F.2)) (Jet2.const reg2m40I)) with
      | none => none
      | some s1F =>
      match Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q0M.1) (Jet2.sq stN.q0M.2)) (Jet2.const reg2m40I)) with
      | none => none
      | some s0M =>
      match Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q1M.1) (Jet2.sq stN.q1M.2)) (Jet2.const reg2m40I)) with
      | none => none
      | some s1M => _) = some vals at heval
    unopt s0F : hs0F ← Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q0F.1) (Jet2.sq stN.q0F.2)) (Jet2.const reg2m40I)) in heval
    unopt s1F : hs1F ← Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q1F.1) (Jet2.sq stN.q1F.2)) (Jet2.const reg2m40I)) in heval
    unopt s0M : hs0M ← Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q0M.1) (Jet2.sq stN.q0M.2)) (Jet2.const reg2m40I)) in heval
    unopt s1M : hs1M ← Jet2.sqrtChecked (Jet2.add (Jet2.add (Jet2.sq stN.q1M.1) (Jet2.sq stN.q1M.2)) (Jet2.const reg2m40I)) in heval
    cases htail : evalTwoCornerNsAux kFull corrFull u3F x0F x1F yF gF d0F d1F
        kMid corrMid u3M x0M x1M yM gM d0M d1M y0J
        width wHiMag wSqDiv24HiMag st0 stN rest with
    | none => rw [htail] at heval; cases heval
    | some tail =>
      rw [htail] at heval
      injection heval with hvals
      subst hvals
      have hstN_valid : TCStateValid stN
          (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t)
          (fun t => Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D1 t)
          (fun t => (c * t) ^ 3 * y0) (fun t => Real.exp (-(c * t) ^ 2 / 2)) D0 D1 y0 a b mid := by
        unfold TCStateValid; rw [hstN_k]; exact ⟨hq0F, hq1F, hgpF, hq0M, hq1M, hgpM⟩
      refine List.Forall₂.cons ?_ (ih hstN_valid htail)
      have hregF := Jet2.enclosesOn_const reg2m40I_mem a b
      have hregM := Jet2.enclosesOn_const reg2m40I_mem mid mid
      have hs0F_enc := Jet2.enclosesOn_sqrtChecked hs0F
        (Jet2.enclosesOn_add (Jet2.enclosesOn_add (Jet2.enclosesOn_sq hq0F.1) (Jet2.enclosesOn_sq hq0F.2)) hregF)
      have hs1F_enc := Jet2.enclosesOn_sqrtChecked hs1F
        (Jet2.enclosesOn_add (Jet2.enclosesOn_add (Jet2.enclosesOn_sq hq1F.1) (Jet2.enclosesOn_sq hq1F.2)) hregF)
      have hs0M_enc := Jet2.enclosesOn_sqrtChecked hs0M
        (Jet2.enclosesOn_add (Jet2.enclosesOn_add (Jet2.enclosesOn_sq hq0M.1) (Jet2.enclosesOn_sq hq0M.2)) hregM)
      have hs1M_enc := Jet2.enclosesOn_sqrtChecked hs1M
        (Jet2.enclosesOn_add (Jet2.enclosesOn_add (Jet2.enclosesOn_sq hq1M.1) (Jet2.enclosesOn_sq hq1M.2)) hregM)
      have hf0F := Jet2.enclosesOn_mul hkF (Jet2.enclosesOn_mul hu3F hs0F_enc)
      have hf1F := Jet2.enclosesOn_mul hkF (Jet2.enclosesOn_mul hu3F hs1F_enc)
      have hf0M := Jet2.enclosesOn_mul hkM (Jet2.enclosesOn_mul hu3M hs0M_enc)
      have hf1M := Jet2.enclosesOn_mul hkM (Jet2.enclosesOn_mul hu3M hs1M_enc)
      subst hmid_eq
      have huLow := le_of_quadTwoCornerUpper hab_le hw_val hw_eq hf0F hf1F hf0M hf1M
        (hint1 n) fun t ht => by
          have hu_nn : 0 ≤ c * t := mul_nonneg hc0 (ha0.trans ht.1)
          have hx0_pos : 0 < Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t :=
            DInterval.pos_of_posGuard hx0_posG (hx0F.mem_v ht)
          have harg_b :
              SInt.ble (DInterval.mulNat (Nat.mul 2 (Nat.sub n 2)) yF.v).hi
                (DInterval.mulNat 3 x0F.v).lo = true := hgates.1
          have hcurv_b :
              SInt.ble (DInterval.mulNat (Nat.sub n 1) stN.gPowF.v).hi
                (DInterval.mulNat (Nat.sub (Nat.mul 2 n) 1) (DInterval.pow x0F.v n)).lo = true :=
            hgates.2
          have harg :
              ((n - 2 : ℕ) : ℝ) * ((c * t) ^ 3 * y0) ≤
                (3 / 2 : ℝ) * (Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t) := by
            have hmL := DInterval.mem_mulNat (Nat.mul 2 (Nat.sub n 2)) (hyF.mem_v ht)
            have hmR := DInterval.mem_mulNat 3 (hx0F.mem_v ht)
            have hble := (SInt.ble_iff_toReal_le _ _).mp harg_b
            have h2 := hmL.2.trans (hble.trans hmR.1)
            change ((2 * (n - 2) : Nat) : ℝ) * ((c * t) ^ 3 * y0) ≤
              (3 : ℝ) * (Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t) at h2
            push_cast at h2; linarith
          have hcurv :
              ((n - 1 : ℕ) : ℝ) * Real.exp (-(c * t) ^ 2 / 2) ^ n ≤
                ((2 * n - 1 : ℕ) : ℝ) *
                  (Real.exp (-(c * t) ^ 2 / 2) + (c * t) ^ 3 * D0 t) ^ n := by
            have hmL := DInterval.mem_mulNat (Nat.sub n 1) (hgpF.mem_v ht)
            have hmR := DInterval.mem_mulNat (Nat.sub (Nat.mul 2 n) 1)
              (DInterval.mem_pow (hx0F.mem_v ht) n)
            have hble := (SInt.ble_iff_toReal_le _ _).mp hcurv_b
            have h2 := hmL.2.trans (hble.trans hmR.1)
            simpa only [show Nat.sub n 1 = n - 1 from rfl,
              show Nat.sub (Nat.mul 2 n) 1 = 2 * n - 1 from rfl] using h2
          have htc := norm_marginalCharFun_pow_sub_exp_le_max_twoCornerQPair P hn2
            hu_nn hy0_nn (by norm_num : (0 : ℝ) ≤ 1 / 1099511627776) hx0_pos harg hcurv
            (hre_bd t ht) (him_bd t ht)
          have hexp_eq : -(n : ℝ) * c ^ 2 * t ^ 2 / 2 = -(n : ℝ) * (c * t) ^ 2 / 2 := by ring
          rw [hexp_eq]
          have hK_nn : 0 ≤ K t := (norm_nonneg _).trans (hk_bd t ht)
          calc
            ‖prawitzKernelK2 t‖ *
                ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * (c * t) ^ 2 / 2) : ℂ)‖ ≤
              K t * max _ _ :=
              mul_le_mul (hk_bd t ht) htc (norm_nonneg _) hK_nn
            _ = max (K t * _) (K t * _) := mul_max_of_nonneg _ _ hK_nn
      have ht₀ : (a + b) / 2 ∈ Set.Icc ((a + b) / 2) ((a + b) / 2) := ⟨le_rfl, le_rfl⟩
      have huNorm := le_of_quadMulUpper hab_le hw hw24 hcF hgpF
        (DInterval.mem_mul (hcM.mem_v ht₀) (hgpM.mem_v ht₀)) (hint3 n) fun t ht => by
          have hexp : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) =
              Real.exp (-(c * t) ^ 2 / 2) ^ n := by
            rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
          rw [hexp]
          exact mul_le_mul_of_nonneg_right (hc_bd t ht) (by positivity)
      exact ⟨huLow, huNorm⟩

private theorem evalSupportLowPanel_sound
    {ns : List Nat} {rhoLo rhoHi R c : URat}
    {dPt m4Pt jsqPt y0Pt a0I : DInterval} {dVal m4Val jsqVal y0Val : ℝ}
    {spec : SupportLowPanelSpec} {vals : List (SInt × SInt)}
    (hd : dPt.mem dVal) (hd_pos : 0 < dVal)
    (hm4 : m4Pt.mem m4Val) (hjsq : jsqPt.mem jsqVal)
    (hy0 : y0Pt.mem y0Val) (hy0_nn : 0 ≤ y0Val)
    (ha0 : a0I.mem fourierProfileA0)
    (heval : evalSupportLowPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I spec = some vals) :
    spec.tL.pos = true ∧ spec.tR.valid = true ∧
      spec.tL.toReal ≤ spec.tR.toReal ∧ spec.tR.toReal ≤ 1 ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal) →
        thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ dVal →
        fourthMoment P ≤ m4Val →
        (∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) →
        (∀ u : ℝ, 0 ≤ u → |(marginalCharFun P u).im| ≤ u ^ 3 * y0Val) →
        List.Forall₂
          (fun (n : ℕ) (p : SInt × SInt) =>
            (∫ t in Set.Ioc spec.tL.toReal spec.tR.toReal,
              ‖prawitzKernelK2 t‖ *
                ‖marginalCharFun P (c.toReal * t) ^ n -
                  (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤ p.1.toReal ∧
            (∫ t in Set.Ioc spec.tL.toReal spec.tR.toReal,
              ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
          ns vals := by
  unfold evalSupportLowPanel at heval
  obtain ⟨hg, heval⟩ := opt_ite_bind_some heval
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hspec_val, ha_pos⟩, hb_val⟩, hrLo_val⟩, hrHi_val⟩, hR_val⟩, hc_pos⟩,
      hrLo1⟩, hrLoHi⟩, hab_lt⟩, hb_lt1⟩
  have ha_val : spec.tL.valid = true := spec.tL.valid_of_pos ha_pos
  have hc_val : c.valid = true := c.valid_of_pos hc_pos
  have hc_r_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos
  have hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true := leVal_one_trans hrLo_val hrLo1 hrLoHi
  obtain ⟨hmid_pos, hmid_val, _, hmid_eq, _, hw_val, hw_eq, ha_r_pos, hab_r, hb_r_lt1⟩ :=
    midpointAndWidth_bounds ha_pos hb_val hab_lt hb_lt1
  have hab_le : spec.tL.toReal ≤ spec.tR.toReal := hab_r.le
  have hb_le1 : spec.tR.toReal ≤ 1 := hb_r_lt1.le
  have hsub01 : Set.Ioc spec.tL.toReal spec.tR.toReal ⊆ Set.Ioc 0 1 :=
    fun _ ht => ⟨ha_r_pos.trans ht.1, ht.2.trans hb_le1⟩
  obtain ⟨hw_le, hw24_le⟩ := width_mags_bounds hab_le hw_val hw_eq
  refine ⟨ha_pos, hb_val, hab_le, hb_le1,
    fun {P} hP hsupp hρ hD hm4_le him_sq him_abs => ?_⟩
  have h4 := BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
  have hint1 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c.toReal * t) ^ n -
          (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖)
      (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n => (hP.integrableOn_prawitzTerm1 n hc_r_pos ⟨zero_lt_one, le_rfl⟩).mono_set hsub01
  have hint3 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2))
      (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n => (integrableOn_prawitzTerm3 n c.toReal ⟨zero_lt_one, le_rfl⟩).mono_set hsub01
  let mid := (midpointAndWidth spec.tL spec.tR).1
  let width := (midpointAndWidth spec.tL spec.tR).2
  have huF_enc := Jet2.enclosesOn_scaleVar ha_val hb_val hc_val
  have huM_enc := Jet2.enclosesOn_scaleVar hmid_val hmid_val hc_val
  cases hmode : spec.mode with
  | darboux =>
    rw [hmode] at heval
    dsimp (config := { proj := false }) only at heval
    unopt kFull : hkF ← Jet2.sharpKernelModeChecked spec.tL spec.tR .exact in heval
    unopt corrFull : hcF ← Jet2.sharpNormalCorrChecked (URat.leVal spec.tR ⟨19, 50⟩) spec.tL spec.tR in heval
    unopt gI : hgI ← DInterval.expNegFourChecked
      (DInterval.divNat (DInterval.sq (Jet2.scaleVar spec.tL spec.tR c).v) 2) in heval
    injection heval with hvals
    subst hvals
    obtain ⟨hk_enc, hk_bd⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkF
    obtain ⟨hc_enc, hc_bd⟩ := Jet2.enclosesOn_sharpNormalCorrChecked hcF
    have hgI_mem : ∀ t ∈ Set.Icc spec.tL.toReal spec.tR.toReal,
        gI.mem (Real.exp (-(c.toReal * t) ^ 2 / 2)) := by
      intro t ht
      have hhalf := DInterval.mem_divNat (DInterval.mem_sq (huF_enc.mem_v ht)) (by decide : 1 ≤ 2)
      have hex := DInterval.mem_expNegFourChecked hgI (by simpa using hhalf)
      have heq : -((c.toReal * t) ^ 2 / 2) = -(c.toReal * t) ^ 2 / 2 := by ring
      rwa [heq] at hex
    clear heval
    induction ns with
    | nil => exact List.Forall₂.nil
    | cons n rest ih =>
      refine List.Forall₂.cons ?_ ih
      have huLow := le_of_darbouxSupUpper hab_le hw_val hw_eq (hint1 n) fun t ht => by
        have hgp := DInterval.mem_pow (hgI_mem t ht) n
        have hprod := DInterval.mem_mul (hk_enc.mem_v ht)
          (DInterval.mem_add (by simpa using DInterval.mem_ofNat 1) hgp)
        have htri := norm_marginalCharFun_mul_pow_sub_exp_le_triangle P n c.toReal t
          (norm_marginalCharFun_le_one P (c.toReal * t))
        rw [one_pow] at htri
        exact (mul_le_mul (hk_bd t ht) htri (norm_nonneg _)
          ((norm_nonneg _).trans (hk_bd t ht))).trans hprod.2
      have huNorm := le_of_darbouxSupUpper hab_le hw_val hw_eq (hint3 n) fun t ht => by
        have hgp := DInterval.mem_pow (hgI_mem t ht) n
        have hprod := DInterval.mem_mul (hc_enc.mem_v ht) hgp
        have hexp : Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) =
            Real.exp (-(c.toReal * t) ^ 2 / 2) ^ n := by
          rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        rw [hexp]
        exact (mul_le_mul_of_nonneg_right (hc_bd t ht) (by positivity)).trans hprod.2
      exact ⟨huLow, huNorm⟩
  | geom modMode kerMode reLo reHi errSq =>
    rw [hmode] at heval
    dsimp (config := { proj := false }) only at heval
    cases ns with
    | nil =>
      injection heval with hvals; subst hvals; exact List.Forall₂.nil
    | cons n0 nsRest =>
      dsimp (config := { proj := false }) only at heval
      unopt mF : hmF ← evalSupportModulusJet true spec.tL spec.tR rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode in heval
      unopt mM : hmM ← evalSupportModulusJet false mid mid rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode in heval
      unopt kF : hkF ← Jet2.sharpKernelModeChecked spec.tL spec.tR kerMode in heval
      unopt kM : hkM ← Jet2.sharpKernelModeChecked mid mid kerMode in heval
      unopt cF : hcF ← Jet2.sharpNormalCorrChecked (URat.leVal spec.tR ⟨19, 50⟩) spec.tL spec.tR in heval
      unopt cM : hcM ← Jet2.sharpNormalCorrChecked (URat.leVal spec.tR ⟨19, 50⟩) mid mid in heval
      unopt gF : hgF ← Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq (Jet2.scaleVar spec.tL spec.tR c)) 2) in heval
      unopt gM : hgM ← Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq (Jet2.scaleVar mid mid c)) 2) in heval
      unopt qseF : hqseF ← Jet2.quadSubExpDivCubeChecked spec.tL spec.tR c in heval
      unopt qseM : hqseM ← Jet2.quadSubExpDivCubeChecked mid mid c in heval
      unopt d0F : hd0F ← evalDeltaLoJet spec.tL spec.tR c rhoLo R (Jet2.scaleVar spec.tL spec.tR c) qseF reLo in heval
      unopt d1F : hd1F ← evalDeltaHiJet spec.tL spec.tR c rhoHi m4Pt (Jet2.scaleVar spec.tL spec.tR c) qseF reHi in heval
      unopt d0M : hd0M ← evalDeltaLoJet mid mid c rhoLo R (Jet2.scaleVar mid mid c) qseM reLo in heval
      unopt d1M : hd1M ← evalDeltaHiJet mid mid c rhoHi m4Pt (Jet2.scaleVar mid mid c) qseM reHi in heval
      cases hsqc : evalSqChoiceChecked d0F d1F (DInterval.add d0F.v d1F.v) errSq with
      | none => rw [hsqc] at heval; cases heval
      | some dSqF =>
        rw [hsqc] at heval
        dsimp (config := { proj := false }) only at heval
        unopt sqF : hsqF ← Jet2.sqrtChecked (Jet2.add (Jet2.add dSqF (Jet2.const jsqPt)) (Jet2.const reg2m40I)) in heval
        unopt sqM : hsqM ← Jet2.sqrtChecked (Jet2.add (Jet2.add (evalSqChoiceUnchecked d0M d1M errSq) (Jet2.const jsqPt)) (Jet2.const reg2m40I)) in heval
        injection heval with hvals
        subst hvals
        obtain ⟨hmF_enc, hm_bd0⟩ := enclosesOn_evalSupportModulusJet hd hd_pos hm4 hjsq ha0 hmF
        obtain ⟨hmM_enc, _⟩ := enclosesOn_evalSupportModulusJet hd hd_pos hm4 hjsq ha0 hmM
        obtain ⟨hkF_enc, hk_bd⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkF
        obtain ⟨hkM_enc, _⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkM
        obtain ⟨hcF_enc, hc_bd⟩ := Jet2.enclosesOn_sharpNormalCorrChecked hcF
        obtain ⟨hcM_enc, _⟩ := Jet2.enclosesOn_sharpNormalCorrChecked hcM
        have hgF_enc : gF.EnclosesOn (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2))
            spec.tL.toReal spec.tR.toReal := by
          have hex := Jet2.enclosesOn_expNegFourChecked hgF
            (by simpa using Jet2.enclosesOn_divNat (Jet2.enclosesOn_sq huF_enc) (by decide : 1 ≤ 2))
          have hfn : (fun t => Real.exp (-((c.toReal * t) ^ 2 / 2))) =
              fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) := funext fun t => congrArg Real.exp (by ring)
          rwa [hfn] at hex
        have hgM_enc : gM.EnclosesOn (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2))
            mid.toReal mid.toReal := by
          have hex := Jet2.enclosesOn_expNegFourChecked hgM
            (by simpa using Jet2.enclosesOn_divNat (Jet2.enclosesOn_sq huM_enc) (by decide : 1 ≤ 2))
          have hfn : (fun t => Real.exp (-((c.toReal * t) ^ 2 / 2))) =
              fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) := funext fun t => congrArg Real.exp (by ring)
          rwa [hfn] at hex
        have hqseF_enc := Jet2.enclosesOn_quadSubExpDivCubeChecked hqseF
        have hqseM_enc := Jet2.enclosesOn_quadSubExpDivCubeChecked hqseM
        obtain ⟨hd0F_enc, hd0_bd⟩ :=
          enclosesOn_evalDeltaLoJet ha_pos hc_pos hrLo_val hR_val huF_enc hqseF_enc hd0F
        obtain ⟨hd1F_enc, hd1_bd⟩ :=
          enclosesOn_evalDeltaHiJet ha_pos hc_pos hrHi_val hrHi1 hm4 huF_enc hqseF_enc hd1F
        obtain ⟨hd0M_enc, _⟩ :=
          enclosesOn_evalDeltaLoJet hmid_pos hc_pos hrLo_val hR_val huM_enc hqseM_enc hd0M
        obtain ⟨hd1M_enc, _⟩ :=
          enclosesOn_evalDeltaHiJet hmid_pos hc_pos hrHi_val hrHi1 hm4 huM_enc hqseM_enc hd1M
        obtain ⟨herrSq_val, hdSqF_enc, hdSq_bd⟩ := sqChoice_sound hsqc hd0F_enc hd1F_enc
        have hdSqM_enc := sqChoiceUnchecked_encloses herrSq_val hd0M_enc hd1M_enc
        have hsqF_enc := Jet2.enclosesOn_sqrtChecked hsqF
          (Jet2.enclosesOn_add (Jet2.enclosesOn_add hdSqF_enc (Jet2.enclosesOn_const hjsq _ _))
            (Jet2.enclosesOn_const reg2m40I_mem _ _))
        have hsqM_enc := Jet2.enclosesOn_sqrtChecked hsqM
          (Jet2.enclosesOn_add (Jet2.enclosesOn_add hdSqM_enc (Jet2.enclosesOn_const hjsq _ _))
            (Jet2.enclosesOn_const reg2m40I_mem _ _))
        have herrF_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_pow huF_enc 3) hsqF_enc
        have herrM_enc := Jet2.enclosesOn_mul (Jet2.enclosesOn_pow huM_enc 3) hsqM_enc
        exact evalGeomNsAux_sound hab_le hmid_eq hw_le hw24_le
          hmF_enc hgF_enc hkF_enc (Jet2.enclosesOn_mul hkF_enc herrF_enc) hcF_enc
          hmM_enc hgM_enc hkM_enc (Jet2.enclosesOn_mul hkM_enc herrM_enc) hcM_enc
          (gpJet_encloses hmF_enc hgF_enc n0) (gpJet_encloses hmM_enc hgM_enc n0)
          hint1 hint3 hk_bd hc_bd
          (hm_bd0 rfl hP hsupp hρ hD hm4_le him_sq)
          (fun t ht => by
            set u := c.toReal * t
            have ht_pos : 0 < t := ha_r_pos.trans_le ht.1
            have hu_pos : 0 < u := mul_pos hc_r_pos ht_pos
            have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
            have hlo_r := hd0_bd hP hsupp hρ.1 t ht
            have hhi_r := hd1_bd hP h4 hρ.2 hm4_le t ht
            set δ := ((marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)) / u ^ 3
            have hδ_mem : δ ∈ Set.Icc (deltaLoReal c rhoLo R reLo t)
                (deltaHiReal c rhoHi m4Val reHi t) := by
              refine ⟨(le_div_iff₀' hu3_pos).mpr (by linarith),
                (div_le_iff₀' hu3_pos).mpr (by linarith)⟩
            have hsum_mem := DInterval.mem_add (hd0F_enc.mem_v ht) (hd1F_enc.mem_v ht)
            have hδ_sq := hdSq_bd t ht hsum_mem δ hδ_mem
            have hre_eq : (marginalCharFun P u).re - Real.exp (-u ^ 2 / 2) = u ^ 3 * δ := by
              dsimp [δ]; field_simp [hu_pos.ne']
            have hre_sq :
                ((marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)) ^ 2 ≤
                  u ^ 6 * sqChoiceReal errSq (deltaLoReal c rhoLo R reLo t)
                    (deltaHiReal c rhoHi m4Val reHi t) := by
              rw [hre_eq, mul_pow, ← pow_mul]
              exact mul_le_mul_of_nonneg_left hδ_sq (by positivity)
            have him_u := him_sq u
            have hnorm := norm_marginalCharFun_sub_exp_le_sqrt_of_sq_le P hre_sq him_u
            calc
              ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
                  Real.sqrt (u ^ 6 * sqChoiceReal errSq (deltaLoReal c rhoLo R reLo t)
                    (deltaHiReal c rhoHi m4Val reHi t) + jsqVal * u ^ 6) := hnorm
              _ ≤ Real.sqrt ((u ^ 3) ^ 2 *
                  ((sqChoiceReal errSq (deltaLoReal c rhoLo R reLo t)
                      (deltaHiReal c rhoHi m4Val reHi t) + jsqVal) +
                    (1 : ℝ) / 1099511627776)) := by
                refine Real.sqrt_le_sqrt ?_
                have hpos_reg : (0 : ℝ) ≤ (u ^ 3) ^ 2 * ((1 : ℝ) / 1099511627776) := by positivity
                linarith [show (u ^ 3) ^ 2 = u ^ 6 by ring]
              _ = u ^ 3 * Real.sqrt
                  ((sqChoiceReal errSq (deltaLoReal c rhoLo R reLo t)
                      (deltaHiReal c rhoHi m4Val reHi t) + jsqVal) +
                    (1 : ℝ) / 1099511627776) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu3_pos.le])
  | twoCorner kerMode reLo reHi =>
    rw [hmode] at heval
    dsimp (config := { proj := false }) only at heval
    unopt kF : hkF ← Jet2.sharpKernelModeChecked spec.tL spec.tR kerMode in heval
    unopt kM : hkM ← Jet2.sharpKernelModeChecked mid mid kerMode in heval
    unopt cF : hcF ← Jet2.sharpNormalCorrChecked (URat.leVal spec.tR ⟨19, 50⟩) spec.tL spec.tR in heval
    unopt cM : hcM ← Jet2.sharpNormalCorrChecked (URat.leVal spec.tR ⟨19, 50⟩) mid mid in heval
    unopt gF : hgF ← Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq (Jet2.scaleVar spec.tL spec.tR c)) 2) in heval
    unopt gM : hgM ← Jet2.expNegFourChecked (Jet2.divNat (Jet2.sq (Jet2.scaleVar mid mid c)) 2) in heval
    unopt qseF : hqseF ← Jet2.quadSubExpDivCubeChecked spec.tL spec.tR c in heval
    unopt qseM : hqseM ← Jet2.quadSubExpDivCubeChecked mid mid c in heval
    unopt d0F : hd0F ← evalDeltaLoJet spec.tL spec.tR c rhoLo R (Jet2.scaleVar spec.tL spec.tR c) qseF reLo in heval
    unopt d1F : hd1F ← evalDeltaHiJet spec.tL spec.tR c rhoHi m4Pt (Jet2.scaleVar spec.tL spec.tR c) qseF reHi in heval
    unopt d0M : hd0M ← evalDeltaLoJet mid mid c rhoLo R (Jet2.scaleVar mid mid c) qseM reLo in heval
    unopt d1M : hd1M ← evalDeltaHiJet mid mid c rhoHi m4Pt (Jet2.scaleVar mid mid c) qseM reHi in heval
    obtain ⟨hx0_posG, heval⟩ := opt_ite_bind_some heval
    obtain ⟨hkF_enc, hk_bd⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkF
    obtain ⟨hkM_enc, _⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkM
    obtain ⟨hcF_enc, hc_bd⟩ := Jet2.enclosesOn_sharpNormalCorrChecked hcF
    obtain ⟨hcM_enc, _⟩ := Jet2.enclosesOn_sharpNormalCorrChecked hcM
    have hgF_enc : gF.EnclosesOn (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2))
        spec.tL.toReal spec.tR.toReal := by
      have hex := Jet2.enclosesOn_expNegFourChecked hgF
        (by simpa using Jet2.enclosesOn_divNat (Jet2.enclosesOn_sq huF_enc) (by decide : 1 ≤ 2))
      have hfn : (fun t => Real.exp (-((c.toReal * t) ^ 2 / 2))) =
          fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) := funext fun t => congrArg Real.exp (by ring)
      rwa [hfn] at hex
    have hgM_enc : gM.EnclosesOn (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2))
        mid.toReal mid.toReal := by
      have hex := Jet2.enclosesOn_expNegFourChecked hgM
        (by simpa using Jet2.enclosesOn_divNat (Jet2.enclosesOn_sq huM_enc) (by decide : 1 ≤ 2))
      have hfn : (fun t => Real.exp (-((c.toReal * t) ^ 2 / 2))) =
          fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) := funext fun t => congrArg Real.exp (by ring)
      rwa [hfn] at hex
    have hqseF_enc := Jet2.enclosesOn_quadSubExpDivCubeChecked hqseF
    have hqseM_enc := Jet2.enclosesOn_quadSubExpDivCubeChecked hqseM
    obtain ⟨hd0F_enc, hd0_bd⟩ :=
      enclosesOn_evalDeltaLoJet ha_pos hc_pos hrLo_val hR_val huF_enc hqseF_enc hd0F
    obtain ⟨hd1F_enc, hd1_bd⟩ :=
      enclosesOn_evalDeltaHiJet ha_pos hc_pos hrHi_val hrHi1 hm4 huF_enc hqseF_enc hd1F
    obtain ⟨hd0M_enc, _⟩ :=
      enclosesOn_evalDeltaLoJet hmid_pos hc_pos hrLo_val hR_val huM_enc hqseM_enc hd0M
    obtain ⟨hd1M_enc, _⟩ :=
      enclosesOn_evalDeltaHiJet hmid_pos hc_pos hrHi_val hrHi1 hm4 huM_enc hqseM_enc hd1M
    have hu3F_enc := Jet2.enclosesOn_pow huF_enc 3
    have hu3M_enc := Jet2.enclosesOn_pow huM_enc 3
    have hx0F_enc := Jet2.enclosesOn_add hgF_enc (Jet2.enclosesOn_mul hu3F_enc hd0F_enc)
    have hx1F_enc := Jet2.enclosesOn_add hgF_enc (Jet2.enclosesOn_mul hu3F_enc hd1F_enc)
    have hx0M_enc := Jet2.enclosesOn_add hgM_enc (Jet2.enclosesOn_mul hu3M_enc hd0M_enc)
    have hx1M_enc := Jet2.enclosesOn_add hgM_enc (Jet2.enclosesOn_mul hu3M_enc hd1M_enc)
    have hy0F_enc := Jet2.enclosesOn_const hy0 spec.tL.toReal spec.tR.toReal
    have hy0M_enc := Jet2.enclosesOn_const hy0 mid.toReal mid.toReal
    have hyF_enc := Jet2.enclosesOn_mul hu3F_enc hy0F_enc
    have hyM_enc := Jet2.enclosesOn_mul hu3M_enc hy0M_enc
    have hzF := Jet2.enclosesOn_const DInterval.mem_zero spec.tL.toReal spec.tR.toReal
    have hzM := Jet2.enclosesOn_const DInterval.mem_zero mid.toReal mid.toReal
    have hoF := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1)
      spec.tL.toReal spec.tR.toReal
    have hoM := Jet2.enclosesOn_const (by simpa using DInterval.mem_ofNat 1)
      mid.toReal mid.toReal
    have hst0_valid : TCStateValid
        ⟨0, (Jet2.const DInterval.zero, Jet2.const DInterval.zero),
         (Jet2.const DInterval.zero, Jet2.const DInterval.zero), Jet2.const (DInterval.ofNat 1),
         (Jet2.const DInterval.zero, Jet2.const DInterval.zero),
         (Jet2.const DInterval.zero, Jet2.const DInterval.zero), Jet2.const (DInterval.ofNat 1)⟩
        (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) + (c.toReal * t) ^ 3 * deltaLoReal c rhoLo R reLo t)
        (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2) + (c.toReal * t) ^ 3 * deltaHiReal c rhoHi m4Val reHi t)
        (fun t => (c.toReal * t) ^ 3 * y0Val)
        (fun t => Real.exp (-(c.toReal * t) ^ 2 / 2))
        (deltaLoReal c rhoLo R reLo) (deltaHiReal c rhoHi m4Val reHi) y0Val
        spec.tL.toReal spec.tR.toReal mid.toReal :=
      ⟨⟨hzF, hzF⟩, ⟨hzF, hzF⟩, hoF, ⟨hzM, hzM⟩, ⟨hzM, hzM⟩, hoM⟩
    exact evalTwoCornerNsAux_sound hab_le hmid_eq hw_val hw_eq hw_le hw24_le
      spec.tL.toReal_nonneg c.toReal_nonneg hy0_nn
      hkF_enc hcF_enc hu3F_enc hx0F_enc hx1F_enc hyF_enc hgF_enc hd0F_enc hd1F_enc
      hkM_enc hcM_enc hu3M_enc hx0M_enc hx1M_enc hyM_enc hgM_enc hd0M_enc hd1M_enc
      hy0F_enc hy0M_enc hx0_posG rfl hst0_valid hst0_valid
      hint1 hint3 hk_bd hc_bd
      (fun t ht => ⟨hd0_bd hP hsupp hρ.1 t ht, hd1_bd hP h4 hρ.2 hm4_le t ht⟩)
      (fun t ht => him_abs (c.toReal * t) (mul_nonneg c.toReal_nonneg (spec.tL.toReal_nonneg.trans ht.1)))
      heval

private theorem evalSupportHighPanel_sound
    {ns : List Nat} {rhoLo rhoHi R c : URat}
    {dPt m4Pt jsqPt a0I : DInterval} {dVal m4Val jsqVal : ℝ}
    {spec : SupportHighPanelSpec} {vals : List SInt}
    (hd : dPt.mem dVal) (hd_pos : 0 < dVal)
    (hm4 : m4Pt.mem m4Val) (hjsq : jsqPt.mem jsqVal)
    (ha0 : a0I.mem fourierProfileA0)
    (heval : evalSupportHighPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I spec = some vals) :
    spec.tL.pos = true ∧ spec.tR.valid = true ∧
      spec.tL.toReal ≤ spec.tR.toReal ∧ spec.tR.toReal ≤ 1 ∧
      ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P →
        (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal) →
        thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal →
        thirdAbsoluteMoment P + surrogateEta P ≤ dVal →
        fourthMoment P ≤ m4Val →
        (∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) →
        List.Forall₂
          (fun (n : ℕ) (uHigh : SInt) =>
            (∫ t in Set.Ioc spec.tL.toReal spec.tR.toReal,
              ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤ uHigh.toReal)
          ns vals := by
  unfold evalSupportHighPanel at heval
  obtain ⟨hg, heval⟩ := opt_ite_bind_some heval
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha_pos⟩, hb_val⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hab_lt⟩, hb_lt1⟩
  obtain ⟨_, _, _, hmid_eq, _, hw_val, hw_eq, ha_r_pos, hab_r, hb_r_lt1⟩ :=
    midpointAndWidth_bounds ha_pos hb_val hab_lt hb_lt1
  have hab_le : spec.tL.toReal ≤ spec.tR.toReal := hab_r.le
  have hb_le1 : spec.tR.toReal ≤ 1 := hb_r_lt1.le
  have hsub_a1 : Set.Ioc spec.tL.toReal spec.tR.toReal ⊆ Set.Ioc spec.tL.toReal 1 :=
    Set.Ioc_subset_Ioc_right hb_le1
  refine ⟨ha_pos, hb_val, hab_le, hb_le1, fun {P} hP hsupp hρ hD hm4_le him_sq => ?_⟩
  have hint2 : ∀ n : ℕ, IntegrableOn
      (fun t => ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n)
      (Set.Ioc spec.tL.toReal spec.tR.toReal) :=
    fun n => (integrableOn_prawitzTerm2 P n c.toReal ⟨ha_r_pos, hab_le.trans hb_le1⟩).mono_set hsub_a1
  let mw := midpointAndWidth spec.tL spec.tR
  cases hsm : spec.smooth with
  | some sm =>
    rcases sm with ⟨modMode, kerMode⟩
    rw [hsm] at heval
    dsimp (config := { proj := false }) only at heval
    unopt mF : hmF ← evalSupportModulusJet true spec.tL spec.tR rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode in heval
    unopt mM : hmM ← evalSupportModulusJet false (midpointAndWidth spec.tL spec.tR).1 (midpointAndWidth spec.tL spec.tR).1 rhoLo rhoHi R c dPt m4Pt jsqPt a0I modMode in heval
    unopt kF : hkF ← Jet2.sharpKernelModeChecked spec.tL spec.tR kerMode in heval
    unopt kM : hkM ← Jet2.sharpKernelModeChecked (midpointAndWidth spec.tL spec.tR).1 (midpointAndWidth spec.tL spec.tR).1 kerMode in heval
    injection heval with hvals
    subst hvals
    obtain ⟨hw_le, hw24_le⟩ := width_mags_bounds hab_le hw_val hw_eq
    obtain ⟨hmF_enc, hm_bd0⟩ := enclosesOn_evalSupportModulusJet hd hd_pos hm4 hjsq ha0 hmF
    obtain ⟨hmM_enc, _⟩ := enclosesOn_evalSupportModulusJet hd hd_pos hm4 hjsq ha0 hmM
    obtain ⟨hkF_enc, hk_bd⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkF
    obtain ⟨hkM_enc, _⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkM
    have hm_bd := hm_bd0 rfl hP hsupp hρ hD hm4_le him_sq
    clear heval
    induction ns with
    | nil => exact List.Forall₂.nil
    | cons n rest ih =>
      unfold evalSupportHighSmoothForNs
      refine List.Forall₂.cons ?_ ih
      have ht₀ : mw.1.toReal ∈ Set.Icc mw.1.toReal mw.1.toReal := ⟨le_rfl, le_rfl⟩
      have hmMid_mem :
          (DInterval.mul kM.v (DInterval.pow mM.v n)).mem
            (sharpKernelMajorant kerMode ((spec.tL.toReal + spec.tR.toReal) / 2) *
              supportModulusMajorant rhoLo rhoHi R c dVal m4Val jsqVal modMode
                ((spec.tL.toReal + spec.tR.toReal) / 2) ^ n) := by
        rw [← hmid_eq]
        exact DInterval.mem_mul (hkM_enc.mem_v ht₀) (DInterval.mem_pow (hmM_enc.mem_v ht₀) n)
      exact le_of_quadMulUpper hab_le hw_le hw24_le hkF_enc (Jet2.enclosesOn_pow hmF_enc n)
        hmMid_mem (hint2 n) fun t ht =>
          mul_le_mul (hk_bd t ht) (pow_le_pow_left₀ (norm_nonneg _) (hm_bd t ht) n)
            (pow_nonneg (norm_nonneg _) n) ((norm_nonneg _).trans (hk_bd t ht))
  | none =>
    rw [hsm] at heval
    dsimp (config := { proj := false }) only at heval
    cases hkF : Jet2.sharpKernelModeChecked spec.tL spec.tR .exact with
    | none => rw [hkF] at heval; cases heval
    | some kFull =>
      rw [hkF] at heval
      injection heval with hvals
      subst hvals
      obtain ⟨hk_enc, hk_bd⟩ := Jet2.enclosesOn_sharpKernelModeChecked hkF
      clear heval
      induction ns with
      | nil => exact List.Forall₂.nil
      | cons n rest ih =>
        refine List.Forall₂.cons ?_ ih
        exact le_of_darbouxSupUpper hab_le hw_val hw_eq (hint2 n) fun t ht => by
          have hpow1 : ‖marginalCharFun P (c.toReal * t)‖ ^ n ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P (c.toReal * t))
          exact (mul_le_of_le_one_right (norm_nonneg _) hpow1).trans
            ((hk_bd t ht).trans (hk_enc.mem_v ht).2)

/-! ### 2.5 Segment-Tree Reduction, Strip/Subcell Bounds, and End-to-End Score Soundness -/

private theorem pairReduce_preserves {α : Type} {Inv : α → Prop}
    (comb : α → α → Option α)
    (hcomb : ∀ a b c, Inv a → Inv b → comb a b = some c → Inv c)
    (pending : Option (Option α)) (xs : List (Option α))
    (hpend : ∀ ox, pending = some ox → ∀ v, ox = some v → Inv v)
    (hxs : ∀ ox ∈ xs, ∀ v, ox = some v → Inv v) :
    ∀ oz ∈ pairReduceAux comb pending xs, ∀ v, oz = some v → Inv v := by
  induction xs generalizing pending with
  | nil =>
    cases pending with
    | none => intro oz hoz; nomatch hoz
    | some ox =>
      intro oz hoz v hv
      simp only [pairReduceAux, List.mem_singleton] at hoz
      subst hoz; exact hpend _ rfl v hv
  | cons oy rest ih =>
    cases pending with
    | none =>
      simp only [pairReduceAux]
      refine ih (some oy) ?_ (fun oz hoz => hxs oz (List.mem_cons_of_mem oy hoz))
      intro ox hox v hv; injection hox with hox_eq; subst hox_eq
      exact hxs oy List.mem_cons_self v hv
    | some ox =>
      simp only [pairReduceAux, List.mem_cons]
      intro oz hoz v hv
      rcases hoz with rfl | hmem
      · cases h1 : ox with
        | none => simp [h1] at hv
        | some vx =>
          cases h2 : oy with
          | none => simp [h1, h2] at hv
          | some vy =>
            simp only [h1, h2] at hv
            exact hcomb vx vy v
              (hpend (some vx) (h1 ▸ rfl) vx rfl)
              (hxs (some vy) (h2 ▸ List.mem_cons_self) vy rfl) hv
      · exact ih none (fun _ h => nomatch h)
          (fun ow how => hxs ow (List.mem_cons_of_mem oy how)) oz hmem v hv

private theorem treeReduce_sound {α : Type} {Inv : α → Prop}
    (comb : α → α → Option α)
    (hcomb : ∀ a b c, Inv a → Inv b → comb a b = some c → Inv c)
    (fuel : Nat) (xs : List (Option α))
    (hxs : ∀ ox ∈ xs, ∀ v, ox = some v → Inv v)
    {out : α} (hout : treeReduceAux comb fuel xs = some out) : Inv out := by
  induction fuel generalizing xs with
  | zero => simp [treeReduceAux] at hout
  | succ fuel' ih =>
    unfold treeReduceAux at hout
    cases xs with
    | nil => simp at hout
    | cons ox rest =>
      cases rest with
      | nil => exact hxs ox List.mem_cons_self out hout
      | cons oy rest2 =>
        exact ih (pairReduceAux comb none (ox :: oy :: rest2))
          (pairReduce_preserves comb hcomb none (ox :: oy :: rest2)
            (fun _ h => nomatch h) hxs) hout

private theorem reduceSegs_sound {α β : Type} {Inv : URat → URat → β → Prop}
    (evalLeaf : α → Option (PanelSeg β)) (comb : β → β → Option β)
    (start finish : URat) (xs : List α)
    (hleaf : ∀ x ∈ xs, ∀ seg, evalLeaf x = some seg →
      seg.lo.pos = true ∧ seg.hi.valid = true ∧
        seg.lo.toReal ≤ seg.hi.toReal ∧ seg.hi.toReal ≤ 1 ∧ Inv seg.lo seg.hi seg.val)
    (hmerge : ∀ lo1 hi1 v1 lo2 hi2 v2 v,
      lo1.pos = true → hi1.valid = true → lo2.pos = true → hi2.valid = true →
      lo1.toReal ≤ hi1.toReal → hi1.toReal = lo2.toReal →
      lo2.toReal ≤ hi2.toReal → hi2.toReal ≤ 1 →
      Inv lo1 hi1 v1 → Inv lo2 hi2 v2 → comb v1 v2 = some v → Inv lo1 hi2 v)
    {out : β} (h : reduceContiguousSegments evalLeaf comb start finish xs = some out) :
    Inv start finish out ∨
      ∃ lo hi : URat, lo.toReal = start.toReal ∧ hi.toReal = finish.toReal ∧ Inv lo hi out := by
  unfold reduceContiguousSegments at h
  obtain ⟨hsf, h1⟩ := opt_ite_bind_some h
  rw [Bool.and_eq_true] at hsf
  cases htr : treeReduceAux (combPanelSeg comb) 20 (mapLeafOption evalLeaf xs) with
  | none => rw [htr] at h1; cases h1
  | some seg =>
    rw [htr] at h1
    dsimp only at h1
    obtain ⟨heq, rfl⟩ := opt_ite_some h1
    rw [Bool.and_eq_true] at heq
    let SegInv : PanelSeg β → Prop := fun s =>
      s.lo.pos = true ∧ s.hi.valid = true ∧
        s.lo.toReal ≤ s.hi.toReal ∧ s.hi.toReal ≤ 1 ∧ Inv s.lo s.hi s.val
    have hmap : ∀ ox ∈ mapLeafOption evalLeaf xs, ∀ s, ox = some s → SegInv s := by
      clear h htr heq
      induction xs with
      | nil => intro ox hox; nomatch hox
      | cons a rest ih =>
        intro ox hox s hs
        simp only [mapLeafOption, List.mem_cons] at hox
        rcases hox with rfl | hmem
        · exact hleaf a List.mem_cons_self s hs
        · exact ih (fun y hy => hleaf y (List.mem_cons_of_mem a hy)) ox hmem s hs
    have hcombSeg : ∀ s1 s2 s3, SegInv s1 → SegInv s2 →
        combPanelSeg comb s1 s2 = some s3 → SegInv s3 := by
      intro s1 s2 s3 hs1 hs2 hc
      unfold combPanelSeg at hc
      obtain ⟨hseam, hc⟩ := opt_ite_bind_some hc
      cases hcv : comb s1.val s2.val with
      | none => rw [hcv] at hc; cases hc
      | some v =>
        rw [hcv] at hc; injection hc with hs3; subst hs3
        have hseam_r := URat.toReal_eq_of_eqVal hs1.2.1 (s2.lo.valid_of_pos hs2.1) hseam
        exact ⟨hs1.1, hs2.2.1, hs1.2.2.1.trans (hseam_r.le.trans hs2.2.2.1), hs2.2.2.2.1,
          hmerge s1.lo s1.hi s1.val s2.lo s2.hi s2.val v
            hs1.1 hs1.2.1 hs2.1 hs2.2.1 hs1.2.2.1 hseam_r hs2.2.2.1 hs2.2.2.2.1
            hs1.2.2.2.2 hs2.2.2.2.2 hcv⟩
    obtain ⟨hlo_pos, hhi_val, _, _, hinv⟩ :=
      treeReduce_sound (combPanelSeg comb) hcombSeg 20 (mapLeafOption evalLeaf xs) hmap htr
    exact Or.inr ⟨seg.lo, seg.hi,
      URat.toReal_eq_of_eqVal (seg.lo.valid_of_pos hlo_pos) hsf.1 heq.1,
      URat.toReal_eq_of_eqVal hhi_val hsf.2 heq.2, hinv⟩

private theorem addLowVec_forall2 {ns : List Nat} {v1 v2 v : List (SInt × SInt)}
    {f1 f2 : Nat → ℝ} {g1 g2 : Nat → ℝ}
    (h1 : List.Forall₂ (fun n (p : SInt × SInt) => f1 n ≤ p.1.toReal ∧ g1 n ≤ p.2.toReal) ns v1)
    (h2 : List.Forall₂ (fun n (p : SInt × SInt) => f2 n ≤ p.1.toReal ∧ g2 n ≤ p.2.toReal) ns v2)
    (hv : addLowVec v1 v2 = some v) :
    List.Forall₂
      (fun n (p : SInt × SInt) => f1 n + f2 n ≤ p.1.toReal ∧ g1 n + g2 n ≤ p.2.toReal) ns v := by
  induction h1 generalizing v2 v with
  | nil =>
    cases h2; unfold addLowVec at hv; injection hv with hv'; subst hv'; exact List.Forall₂.nil
  | cons hp1 _ ih =>
    cases h2 with
    | cons hp2 h2rest =>
      unfold addLowVec at hv
      cases hr : addLowVec _ _ with
      | none => rw [hr] at hv; cases hv
      | some rest =>
        rw [hr] at hv; injection hv with hv'; subst hv'
        refine List.Forall₂.cons ?_ (ih h2rest hr)
        rw [SInt.toReal_add, SInt.toReal_add]
        exact ⟨add_le_add hp1.1 hp2.1, add_le_add hp1.2 hp2.2⟩

private theorem addHighVec_forall2 {ns : List Nat} {v1 v2 v : List SInt}
    {f1 f2 : Nat → ℝ}
    (h1 : List.Forall₂ (fun n (u : SInt) => f1 n ≤ u.toReal) ns v1)
    (h2 : List.Forall₂ (fun n (u : SInt) => f2 n ≤ u.toReal) ns v2)
    (hv : addHighVec v1 v2 = some v) :
    List.Forall₂ (fun n (u : SInt) => f1 n + f2 n ≤ u.toReal) ns v := by
  induction h1 generalizing v2 v with
  | nil =>
    cases h2; unfold addHighVec at hv; injection hv with hv'; subst hv'; exact List.Forall₂.nil
  | cons hp1 _ ih =>
    cases h2 with
    | cons hp2 h2rest =>
      unfold addHighVec at hv
      cases hr : addHighVec _ _ with
      | none => rw [hr] at hv; cases hv
      | some rest =>
        rw [hr] at hv; injection hv with hv'; subst hv'
        refine List.Forall₂.cons ?_ (ih h2rest hr)
        rw [SInt.toReal_add]
        exact add_le_add hp1 hp2

private theorem checkSupportLowPanels_sound
    {ns : List Nat} {rhoLo rhoHi R c eps tau : URat}
    {dPt m4Pt jsqPt y0Pt a0I : DInterval} {dVal m4Val jsqVal y0Val : ℝ}
    {panels : List SupportLowPanelSpec} {lowTotals : List (SInt × SInt)}
    (hd : dPt.mem dVal) (hd_pos : 0 < dVal)
    (hm4 : m4Pt.mem m4Val) (hjsq : jsqPt.mem jsqVal)
    (hy0 : y0Pt.mem y0Val) (hy0_nn : 0 ≤ y0Val) (ha0 : a0I.mem fourierProfileA0)
    (h : checkSupportLowPanels ns rhoLo rhoHi R c eps tau dPt m4Pt jsqPt y0Pt a0I panels =
      some lowTotals)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (hc_pos : 0 < c.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ dVal)
    (hm4_le : fourthMoment P ≤ m4Val)
    (him_sq : ∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6)
    (him_abs : ∀ u : ℝ, 0 ≤ u → |(marginalCharFun P u).im| ≤ u ^ 3 * y0Val) :
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc eps.toReal tau.toReal,
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c.toReal * t) ^ n -
              (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤ p.1.toReal ∧
        (∫ t in Set.Ioc eps.toReal tau.toReal,
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns lowTotals := by
  let Inv : URat → URat → List (SInt × SInt) → Prop := fun lo hi vals =>
    List.Forall₂
      (fun (n : ℕ) (p : SInt × SInt) =>
        (∫ t in Set.Ioc lo.toReal hi.toReal,
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c.toReal * t) ^ n -
              (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤ p.1.toReal ∧
        (∫ t in Set.Ioc lo.toReal hi.toReal,
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2)) ≤ p.2.toReal)
      ns vals
  have hred := reduceSegs_sound (Inv := Inv)
    (supportLowLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I) addLowVec eps tau panels
    (fun p _ seg hseg => by
      unfold supportLowLeaf at hseg
      cases he : evalSupportLowPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt y0Pt a0I p with
      | none => rw [he] at hseg; cases hseg
      | some v =>
        rw [he] at hseg; injection hseg with hs; subst hs
        obtain ⟨h1, h2, h3, h4, h5⟩ :=
          evalSupportLowPanel_sound hd hd_pos hm4 hjsq hy0 hy0_nn ha0 he
        exact ⟨h1, h2, h3, h4, h5 hP hsupp hρ hD hm4_le him_sq him_abs⟩)
    (fun lo1 hi1 v1 lo2 hi2 v2 v hlo1_pos _ _ _ h12 hseam h23 hhi2_1 hv1 hv2 hcomb => by
      have hlo1_r : 0 < lo1.toReal := lo1.toReal_pos_of_pos hlo1_pos
      have hcomb2 := addLowVec_forall2 hv1 hv2 hcomb
      rw [hseam] at hcomb2
      have h12' : lo1.toReal ≤ lo2.toReal := hseam ▸ h12
      refine hcomb2.imp fun n p hp => ?_
      have hsub1 : Set.Ioc lo1.toReal lo2.toReal ⊆ Set.Ioc 0 1 :=
        fun _ ht => ⟨hlo1_r.trans ht.1, ht.2.trans (h23.trans hhi2_1)⟩
      have hsub2 : Set.Ioc lo2.toReal hi2.toReal ⊆ Set.Ioc 0 1 :=
        fun _ ht => ⟨(hlo1_r.trans_le h12').trans ht.1, ht.2.trans hhi2_1⟩
      have hi1_int := hP.integrableOn_prawitzTerm1 n hc_pos ⟨zero_lt_one, le_rfl⟩
      have hi3_int := integrableOn_prawitzTerm3 n c.toReal ⟨zero_lt_one, le_rfl⟩
      let f1 : ℝ → ℝ := fun t =>
        ‖prawitzKernelK2 t‖ *
          ‖marginalCharFun P (c.toReal * t) ^ n -
            (Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2) : ℂ)‖
      let f3 : ℝ → ℝ := fun t =>
        ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
          Real.exp (-(n : ℝ) * c.toReal ^ 2 * t ^ 2 / 2)
      have hsplit1 :
          (∫ t in Set.Ioc lo1.toReal hi2.toReal, f1 t) =
            (∫ t in Set.Ioc lo1.toReal lo2.toReal, f1 t) +
              ∫ t in Set.Ioc lo2.toReal hi2.toReal, f1 t := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc h12' h23]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi1_int.mono_set hsub1) (hi1_int.mono_set hsub2)
      have hsplit3 :
          (∫ t in Set.Ioc lo1.toReal hi2.toReal, f3 t) =
            (∫ t in Set.Ioc lo1.toReal lo2.toReal, f3 t) +
              ∫ t in Set.Ioc lo2.toReal hi2.toReal, f3 t := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc h12' h23]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi3_int.mono_set hsub1) (hi3_int.mono_set hsub2)
      dsimp only [f1, f3] at hsplit1 hsplit3
      rw [hsplit1, hsplit3]
      exact hp)
    h
  rcases hred with hinv | ⟨lo, hi, hlo, hhi, hinv⟩
  · exact hinv
  · dsimp [Inv] at hinv; rwa [hlo, hhi] at hinv

private theorem checkSupportHighPanels_sound
    {ns : List Nat} {rhoLo rhoHi R c tau finish : URat}
    {dPt m4Pt jsqPt a0I : DInterval} {dVal m4Val jsqVal : ℝ}
    {panels : List SupportHighPanelSpec} {highTotals : List SInt}
    (hd : dPt.mem dVal) (hd_pos : 0 < dVal)
    (hm4 : m4Pt.mem m4Val) (hjsq : jsqPt.mem jsqVal) (ha0 : a0I.mem fourierProfileA0)
    (h : checkSupportHighPanels ns rhoLo rhoHi R c tau finish dPt m4Pt jsqPt a0I panels =
      some highTotals)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ dVal)
    (hm4_le : fourthMoment P ≤ m4Val)
    (him_sq : ∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) :
    List.Forall₂
      (fun (n : ℕ) (uHigh : SInt) =>
        (∫ t in Set.Ioc tau.toReal finish.toReal,
          ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤ uHigh.toReal)
      ns highTotals := by
  let Inv : URat → URat → List SInt → Prop := fun lo hi vals =>
    List.Forall₂
      (fun (n : ℕ) (uHigh : SInt) =>
        (∫ t in Set.Ioc lo.toReal hi.toReal,
          ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n) ≤ uHigh.toReal)
      ns vals
  have hred := reduceSegs_sound (Inv := Inv)
    (supportHighLeaf ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I) addHighVec tau finish panels
    (fun p _ seg hseg => by
      unfold supportHighLeaf at hseg
      cases he : evalSupportHighPanel ns rhoLo rhoHi R c dPt m4Pt jsqPt a0I p with
      | none => rw [he] at hseg; cases hseg
      | some v =>
        rw [he] at hseg; injection hseg with hs; subst hs
        obtain ⟨h1, h2, h3, h4, h5⟩ :=
          evalSupportHighPanel_sound hd hd_pos hm4 hjsq ha0 he
        exact ⟨h1, h2, h3, h4, h5 hP hsupp hρ hD hm4_le him_sq⟩)
    (fun lo1 hi1 v1 lo2 hi2 v2 v hlo1_pos _ _ _ h12 hseam h23 hhi2_1 hv1 hv2 hcomb => by
      have hlo1_r : 0 < lo1.toReal := lo1.toReal_pos_of_pos hlo1_pos
      have hcomb2 := addHighVec_forall2 hv1 hv2 hcomb
      rw [hseam] at hcomb2
      have h12' : lo1.toReal ≤ lo2.toReal := hseam ▸ h12
      refine hcomb2.imp fun n u hu => ?_
      have hi2_int := integrableOn_prawitzTerm2 P n c.toReal ⟨hlo1_r, (h12'.trans h23).trans hhi2_1⟩
      have hsub1 : Set.Ioc lo1.toReal lo2.toReal ⊆ Set.Ioc lo1.toReal 1 :=
        Set.Ioc_subset_Ioc_right (h23.trans hhi2_1)
      have hsub2 : Set.Ioc lo2.toReal hi2.toReal ⊆ Set.Ioc lo1.toReal 1 :=
        fun _ ht => ⟨h12'.trans_lt ht.1, ht.2.trans hhi2_1⟩
      let f2 : ℝ → ℝ := fun t => ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c.toReal * t)‖ ^ n
      have hsplit :
          (∫ t in Set.Ioc lo1.toReal hi2.toReal, f2 t) =
            (∫ t in Set.Ioc lo1.toReal lo2.toReal, f2 t) +
              ∫ t in Set.Ioc lo2.toReal hi2.toReal, f2 t := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc h12' h23]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi2_int.mono_set hsub1) (hi2_int.mono_set hsub2)
      dsimp only [f2] at hsplit
      rwa [hsplit])
    h
  rcases hred with hinv | ⟨lo, hi, hlo, hhi, hinv⟩
  · exact hinv
  · dsimp [Inv] at hinv; rwa [hlo, hhi] at hinv

private theorem surrogateB_le_of_checkSurrogateBHiQuad {r bHi : URat}
    (h : checkSurrogateBHiQuad r bHi = true) :
    surrogateB r.toReal ≤ bHi.toReal := by
  unfold checkSurrogateBHiQuad at h
  simp only [Bool.and_eq_true] at h
  exact URat.surrogateB_le_toReal_of_quad h.1.1 h.1.2 h.2

private theorem computeStripDBaseHi_sound
    {rhoLo rhoHi R bRhoHiHi bRhoLoHi sRhoLo : URat} {dStripHi : SInt}
    (h : computeStripDBaseHi rhoLo rhoHi R bRhoHiHi bRhoLoHi sRhoLo = some dStripHi)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal) :
    thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi.toReal := by
  unfold computeStripDBaseHi at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨hrLo_val, hrHi_val⟩, hR_pos⟩, _⟩, _⟩
  have hR_val : R.valid = true := R.valid_of_pos hR_pos
  have hrLo_d : 0 < (rhoLo.den : ℝ) := rhoLo.den_pos_of_valid hrLo_val
  have hR_d : 0 < (R.den : ℝ) := R.den_pos_of_valid hR_val
  dsimp (config := { proj := false }) only at h
  split at h
  · rename_i hR_sq_ble
    simp (config := { proj := false }) only [SInt.letForce_eq] at h
    obtain ⟨hbHi_ok, rfl⟩ := opt_ite_some h
    have hbHi_val : bRhoHiHi.valid = true := by
      unfold checkSurrogateBHiQuad at hbHi_ok
      simp only [Bool.and_eq_true] at hbHi_ok; exact hbHi_ok.1.2
    have hR_sq : R.toReal ^ 2 ≤ rhoLo.toReal ^ 2 + 8 := by
      have hnat := Nat.le_of_ble_eq_true hR_sq_ble
      have hreal :
          ((R.num : ℝ) * (R.num : ℝ)) * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ)) ≤
            ((R.den : ℝ) * (R.den : ℝ)) *
              ((rhoLo.num : ℝ) * (rhoLo.num : ℝ) + 8 * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) := by
        exact_mod_cast hnat
      unfold URat.toReal
      have hden : 0 < (R.den : ℝ) ^ 2 * (rhoLo.den : ℝ) ^ 2 := by positivity
      have hrew :
          (rhoLo.num : ℝ) ^ 2 / (rhoLo.den : ℝ) ^ 2 + 8 -
              (R.num : ℝ) ^ 2 / (R.den : ℝ) ^ 2 =
            (((R.den : ℝ) * (R.den : ℝ)) *
              ((rhoLo.num : ℝ) * (rhoLo.num : ℝ) + 8 * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) -
              ((R.num : ℝ) * (R.num : ℝ)) * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) /
              ((R.den : ℝ) ^ 2 * (rhoLo.den : ℝ) ^ 2) := by
        field_simp [hR_d.ne', hrLo_d.ne']
      rw [div_pow, div_pow]
      exact sub_nonneg.mp (hrew ▸ div_nonneg (by linarith) hden.le)
    have hbase := hP.add_surrogateEta_le_of_R_sq_le hsupp rhoLo.toReal_nonneg hρ hR_sq
      (surrogateB_le_of_checkSurrogateBHiQuad hbHi_ok)
    have hmem := DInterval.mem_add (DInterval.mem_ofURat hrHi_val) (DInterval.mem_ofURat hbHi_val)
    exact hbase.trans hmem.2
  · obtain ⟨hg2, h⟩ := opt_ite_bind_some h
    simp only [Bool.and_eq_true] at hg2
    rcases hg2 with ⟨⟨hs_val, hbLo_ok⟩, hs_le_R⟩
    obtain ⟨hs_sq_ble, h⟩ := opt_ite_bind_some h
    simp (config := { proj := false }) only [SInt.letForce_eq] at h
    obtain ⟨h4R_pos, rfl⟩ := opt_ite_some h
    have hbLo_val : bRhoLoHi.valid = true := by
      unfold checkSurrogateBHiQuad at hbLo_ok
      simp only [Bool.and_eq_true] at hbLo_ok; exact hbLo_ok.1.2
    have hs_d : 0 < (sRhoLo.den : ℝ) := sRhoLo.den_pos_of_valid hs_val
    have hs_sq : sRhoLo.toReal ^ 2 ≤ rhoLo.toReal ^ 2 + 8 := by
      have hnat := Nat.le_of_ble_eq_true hs_sq_ble
      have hreal :
          ((sRhoLo.num : ℝ) * (sRhoLo.num : ℝ)) * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ)) ≤
            ((sRhoLo.den : ℝ) * (sRhoLo.den : ℝ)) *
              ((rhoLo.num : ℝ) * (rhoLo.num : ℝ) + 8 * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) := by
        exact_mod_cast hnat
      unfold URat.toReal
      have hden : 0 < (sRhoLo.den : ℝ) ^ 2 * (rhoLo.den : ℝ) ^ 2 := by positivity
      have hrew :
          (rhoLo.num : ℝ) ^ 2 / (rhoLo.den : ℝ) ^ 2 + 8 -
              (sRhoLo.num : ℝ) ^ 2 / (sRhoLo.den : ℝ) ^ 2 =
            (((sRhoLo.den : ℝ) * (sRhoLo.den : ℝ)) *
              ((rhoLo.num : ℝ) * (rhoLo.num : ℝ) + 8 * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) -
              ((sRhoLo.num : ℝ) * (sRhoLo.num : ℝ)) * ((rhoLo.den : ℝ) * (rhoLo.den : ℝ))) /
              ((sRhoLo.den : ℝ) ^ 2 * (rhoLo.den : ℝ) ^ 2) := by
        field_simp [hs_d.ne', hrLo_d.ne']
      rw [div_pow, div_pow]
      exact sub_nonneg.mp (hrew ▸ div_nonneg (by linarith) hden.le)
    have hsR : sRhoLo.toReal ≤ R.toReal := URat.toReal_le_of_leVal hs_val hR_val hs_le_R
    have hbase := hP.add_surrogateEta_le_of_sqrt_witness hsupp rhoLo.toReal_nonneg hρ
      (surrogateB_le_of_checkSurrogateBHiQuad hbLo_ok) sRhoLo.toReal_nonneg hs_sq hsR
    have hR_mem := DInterval.mem_ofURat hR_val
    have hcorr_mem := DInterval.mem_divPos h4R_pos
      (DInterval.mem_sq (DInterval.mem_sub hR_mem (DInterval.mem_ofURat hs_val)))
      (by simpa using DInterval.mem_mulNat 4 hR_mem)
    have htot_mem := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_ofURat hrHi_val) (DInterval.mem_ofURat hbLo_val))
      hcorr_mem
    exact hbase.trans htot_mem.2

private theorem letForce4_some {a b c d x y z w : DInterval}
    (h : (a.letForce fun dP =>
      b.letForce fun mP =>
        c.letForce fun jP =>
          d.letForce fun yP => some (dP, mP, jP, yP)) = some (x, y, z, w)) :
    a = x ∧ b = y ∧ c = z ∧ d = w := by
  simp only [DInterval.letForce_eq] at h
  injection h with ht
  simpa only [Prod.mk.injEq, and_assoc] using ht

private theorem ofURat_lo_toReal_nonneg (q : URat) :
    0 ≤ (DInterval.ofURat q).lo.toReal := by
  have hlo : (DInterval.ofURat q).lo =
      ⟨false, Nat.div (Nat.mul prawitzGridScale q.num) q.den⟩ := rfl
  rw [hlo]
  unfold SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, div_nonneg_iff]
  exact Or.inl ⟨by positivity, prawitzGridScale_pos.le⟩

private theorem subcellZLo_bounds
    {rhoHi bRhoHiLo hLo hHi betaHi : URat}
    (hrHi_val : rhoHi.valid = true) (hb_val : bRhoHiLo.valid = true)
    (hb_quad : checkBetaHiLoQuad rhoHi bRhoHiLo = true)
    (hhLo_val : hLo.valid = true) (hhHi_val : hHi.valid = true)
    (hbHi_val : betaHi.valid = true) (hbHi_le1 : URat.leVal betaHi ⟨1, 1⟩ = true)
    (hhHi_posG : (DInterval.ofURat hHi).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hh : absFirstMoment P ∈ Set.Icc hLo.toReal hHi.toReal)
    (hb : |signedSecondMoment P| ≤ betaHi.toReal) :
    0 ≤ (subcellZLo rhoHi bRhoHiLo hLo hHi betaHi).toReal ∧
      (subcellZLo rhoHi bRhoHiLo hLo hHi betaHi).toReal ≤ rhoHi.toReal ∧
      (subcellZLo rhoHi bRhoHiLo hLo hHi betaHi).toReal ≤ surrogateZeta P := by
  let rI := DInterval.ofURat rhoHi
  let hHiI := DInterval.ofURat hHi
  let z1 := (DInterval.ofURat hLo).lo
  let z2 := (DInterval.sub (DInterval.divPos (DInterval.ofNat 2) hHiI) rI).lo
  let z3 := (DInterval.ofURat bRhoHiLo).lo
  let z4 := (DInterval.divPos
    (DInterval.sub (DInterval.ofNat 1) (DInterval.sq (DInterval.ofURat betaHi))) hHiI).lo
  have hz_eq : subcellZLo rhoHi bRhoHiLo hLo hHi betaHi =
      SInt.min rI.lo (SInt.maxZero (SInt.max (SInt.max z1 z2) (SInt.max z3 z4))) := rfl
  have hrI := DInterval.mem_ofURat hrHi_val
  have hhLoI := DInterval.mem_ofURat hhLo_val
  have hhHiI := DInterval.mem_ofURat hhHi_val
  have hbetaHiI := DInterval.mem_ofURat hbHi_val
  have hb_surr : bRhoHiLo.toReal ≤ surrogateB rhoHi.toReal := by
    unfold checkBetaHiLoQuad at hb_quad
    simp only [Bool.and_eq_true] at hb_quad
    exact URat.toReal_le_surrogateB_of_quad hrHi_val hb_val hb_quad.2
  have hbHi_r1 : betaHi.toReal ≤ 1 := by
    have hm := URat.toReal_le_of_leVal hbHi_val (by decide) hbHi_le1
    simpa [URat.toReal] using hm
  have hz_subcell := hP.surrogateZeta_ge_subcell_max hr hh hb_surr hb hbHi_r1
  have hz2_le : z2.toReal ≤ 2 / hHi.toReal - rhoHi.toReal :=
    (DInterval.mem_sub (DInterval.mem_divPos hhHi_posG
      (by simpa using DInterval.mem_ofNat 2) hhHiI) hrI).1
  have hz4_le : z4.toReal ≤ (1 - betaHi.toReal ^ 2) / hHi.toReal :=
    (DInterval.mem_divPos hhHi_posG
      (DInterval.mem_sub (by simpa using DInterval.mem_ofNat 1)
        (DInterval.mem_sq hbetaHiI)) hhHiI).1
  rw [hz_eq, SInt.toReal_min]
  refine ⟨le_min (ofURat_lo_toReal_nonneg rhoHi) ?_,
    (min_le_left _ _).trans hrI.1, (min_le_right _ _).trans ?_⟩
  · rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  · rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_max, SInt.toReal_max]
    refine max_le (hP.absFirstMoment_pos.le.trans hP.absFirstMoment_le_surrogateZeta) ?_
    exact (max_le_max (max_le_max hhLoI.1 hz2_le)
      (max_le_max (DInterval.mem_ofURat hb_val).1 hz4_le)).trans hz_subcell

private theorem subcellJsqHi_ge {rhoHi : URat} {zLo : SInt}
    (hrHi_val : rhoHi.valid = true) (hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hz_nn : 0 ≤ zLo.toReal) (hz_le_r : zLo.toReal ≤ rhoHi.toReal) :
    prawitzCellJsquare rhoHi.toReal zLo.toReal ≤ (subcellJsqHi rhoHi zLo).toReal := by
  unfold subcellJsqHi
  have hrI := DInterval.mem_ofURat hrHi_val
  have hrSub1_eq := rSub1_toReal_eq hrHi_val hrHi1
  have hrSub1I : (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩).mem
      (rhoHi.toReal - 1) := hrSub1_eq ▸ DInterval.mem_ofURat hrHi_val
  have h53I : (DInterval.ofURat ⟨5, 3⟩).mem (5 / 3 : ℝ) := by
    have hm := DInterval.mem_ofURat (q := ⟨5, 3⟩) (by decide)
    simpa [URat.toReal] using hm
  let c1 := DInterval.mul (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩)
    (DInterval.add (DInterval.ofURat rhoHi) (DInterval.ofURat ⟨5, 3⟩))
  let c2 := DInterval.sub (DInterval.sq (DInterval.ofURat rhoHi)) (DInterval.sq ⟨zLo, zLo⟩)
  have hc1_mem : c1.mem ((rhoHi.toReal - 1) * (rhoHi.toReal + 5 / 3)) :=
    DInterval.mem_mul hrSub1I (DInterval.mem_add hrI h53I)
  have hc2_mem : c2.mem (rhoHi.toReal ^ 2 - zLo.toReal ^ 2) :=
    DInterval.mem_sub (DInterval.mem_sq hrI)
      (DInterval.mem_sq (⟨le_rfl, le_rfl⟩ : (⟨zLo, zLo⟩ : DInterval).mem zLo.toReal))
  have hm_le :
      min ((rhoHi.toReal - 1) * (rhoHi.toReal + 5 / 3)) (rhoHi.toReal ^ 2 - zLo.toReal ^ 2) ≤
        (SInt.maxZero (SInt.min c1.hi c2.hi)).toReal := by
    rw [SInt.toReal_maxZero, SInt.toReal_min c1.hi c2.hi]
    exact (min_le_min hc1_mem.2 hc2_mem.2).trans (le_max_right 0 _)
  have hm_nn :
      0 ≤ min ((rhoHi.toReal - 1) * (rhoHi.toReal + 5 / 3))
        (rhoHi.toReal ^ 2 - zLo.toReal ^ 2) := by
    have hr1_r : 1 ≤ rhoHi.toReal := by
      have hm := URat.toReal_le_of_leVal (by decide) hrHi_val hrHi1
      simpa [URat.toReal] using hm
    exact le_min (mul_nonneg (by linarith) (by linarith))
      (by nlinarith [pow_le_pow_left₀ hz_nn hz_le_r 2])
  have hdiv := DInterval.mem_divNat
    (a := ⟨SInt.zero, SInt.maxZero (SInt.min c1.hi c2.hi)⟩)
    (x := min ((rhoHi.toReal - 1) * (rhoHi.toReal + 5 / 3))
      (rhoHi.toReal ^ 2 - zLo.toReal ^ 2))
    ⟨by rw [SInt.toReal_zero]; exact hm_nn, hm_le⟩ (by decide : 1 ≤ 36)
  have h36 : ((36 : Nat) : ℝ) = 36 := by norm_num
  unfold prawitzCellJsquare
  exact (by rw [← h36]; exact hdiv.2)

private theorem subcellDHi_bounds {rhoLo rhoHi R hLo hHi : URat} {zLo dStripHi : SInt}
    (hrLo_val : rhoLo.valid = true) (hrHi_val : rhoHi.valid = true)
    (hR_val : R.valid = true) (hhLo_val : hLo.valid = true) (hhHi_val : hHi.valid = true)
    (hR_posG : (DInterval.ofURat R).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hz_nn : 0 ≤ zLo.toReal) (hz_surr : zLo.toReal ≤ surrogateZeta P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hdStrip : thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi.toReal)
    (hh : absFirstMoment P ∈ Set.Icc hLo.toReal hHi.toReal) :
    0 < (subcellDHi rhoLo rhoHi R hLo hHi zLo dStripHi).toReal ∧
      thirdAbsoluteMoment P + surrogateEta P ≤
        (subcellDHi rhoLo rhoHi R hLo hHi zLo dStripHi).toReal := by
  let rI := DInterval.ofURat rhoHi
  let hHiI := DInterval.ofURat hHi
  let dTrivHi := (DInterval.add rI hHiI).hi
  let excessI := DInterval.divPos
    (DInterval.sub
      (DInterval.mul (DInterval.ofURat hLo) (DInterval.add (DInterval.ofURat rhoLo) ⟨zLo, zLo⟩))
      (DInterval.ofNat 2))
    (DInterval.ofURat R)
  let dSameHi := (DInterval.sub (DInterval.add rI hHiI) excessI).hi
  have hd_eq : subcellDHi rhoLo rhoHi R hLo hHi zLo dStripHi =
      SInt.max (DInterval.ofNat 1).lo (SInt.min dTrivHi (SInt.min dStripHi dSameHi)) := rfl
  have hrI := DInterval.mem_ofURat hrHi_val
  have hrRadI := DInterval.mem_ofURat hR_val
  have hhLoI := DInterval.mem_ofURat hhLo_val
  have hhHiI := DInterval.mem_ofURat hhHi_val
  have hdTriv : thirdAbsoluteMoment P + surrogateEta P ≤ dTrivHi.toReal :=
    (add_le_add hρ.2 (hP.surrogateEta_le_absFirstMoment.trans hh.2)).trans
      (DInterval.mem_add hrI hhHiI).2
  have hdSame : thirdAbsoluteMoment P + surrogateEta P ≤ dSameHi.toReal := by
    have h1 := hP.add_surrogateEta_le_of_sameSign_excess hsupp
      rhoLo.toReal_nonneg hρ hLo.toReal_nonneg hh hz_nn hz_surr
    have hex_mem := DInterval.mem_divPos hR_posG
      (DInterval.mem_sub
        (DInterval.mem_mul hhLoI
          (DInterval.mem_add (DInterval.mem_ofURat hrLo_val)
            (⟨le_rfl, le_rfl⟩ : (⟨zLo, zLo⟩ : DInterval).mem zLo.toReal)))
        (by simpa using DInterval.mem_ofNat 2)) hrRadI
    exact h1.trans (DInterval.mem_sub (DInterval.mem_add hrI hhHiI) hex_mem).2
  rw [hd_eq, SInt.toReal_max, SInt.toReal_min, SInt.toReal_min]
  refine ⟨?_, (le_min hdTriv (le_min hdStrip hdSame)).trans (le_max_right _ _)⟩
  rw [DInterval.toReal_ofNat_lo]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : Nat)) (le_max_left _ _)

private theorem m4_combine_hi {x v1 v2 v3 : ℝ} {I1 I2 I3 : DInterval}
    (h1 : x ≤ v1) (hm1 : I1.mem v1)
    (h2 : x ≤ v2) (hm2 : I2.mem v2)
    (h3 : x ≤ v3) (hm3 : I3.mem v3) :
    x ≤ (combineM4Intervals I1 I2 I3).toReal := by
  unfold combineM4Intervals
  rw [SInt.toReal_maxZero, SInt.toReal_min, SInt.toReal_min]
  exact (le_min (le_min (h1.trans hm1.2) (h2.trans hm2.2)) (h3.trans hm3.2)).trans
    (le_max_right 0 _)

private theorem subcellM4HankelI_mem {rhoHi R hHi : URat} {sc : SupportSubcellSpec}
    (hrHi_val : rhoHi.valid = true)
    (hR_val : R.valid = true) (hhHi_val : hHi.valid = true)
    (hbLo_val : sc.betaLo.valid = true) (hbHi_val : sc.betaHi.valid = true)
    (hs_val : sc.sWit.valid = true) (ht_val : sc.tWit.valid = true)
    (hts_ble : URat.leVal sc.tWit sc.sWit = true)
    (hmHi_posG : (DInterval.divNat (DInterval.ofURat hHi) 2).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hr : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hh_hi : absFirstMoment P ≤ hHi.toReal)
    (hbeta : |signedSecondMoment P| ∈ Set.Icc sc.betaLo.toReal sc.betaHi.toReal) :
    ∃ v : ℝ, fourthMoment P ≤ v ∧ (subcellM4HankelI rhoHi R hHi sc).mem v := by
  unfold subcellM4HankelI
  have hrI := DInterval.mem_ofURat hrHi_val
  have hrRadI := DInterval.mem_ofURat hR_val
  have hhHiI := DInterval.mem_ofURat hhHi_val
  have hbetaHiI := DInterval.mem_ofURat hbHi_val
  have hts_r : sc.tWit.toReal ≤ sc.sWit.toReal := URat.toReal_le_of_leVal ht_val hs_val hts_ble
  have hlin := hP.fourthMoment_le_signwise_hankel_linear hsupp hr hh_hi hbeta
    sc.tWit.toReal_nonneg hts_r
  let sSubTURat : URat :=
    ⟨Nat.sub (Nat.mul sc.sWit.num sc.tWit.den) (Nat.mul sc.tWit.num sc.sWit.den),
     Nat.mul sc.sWit.den sc.tWit.den⟩
  have hsSubT_val : sSubTURat.valid = true := by
    unfold URat.valid at hs_val ht_val ⊢
    exact Nat.ble_eq_true_of_le
      (Nat.mul_le_mul (Nat.le_of_ble_eq_true hs_val) (Nat.le_of_ble_eq_true ht_val))
  have hsSubT_eq : sSubTURat.toReal = sc.sWit.toReal - sc.tWit.toReal := by
    have hnat : sc.tWit.num * sc.sWit.den ≤ sc.sWit.num * sc.tWit.den :=
      Nat.le_of_ble_eq_true hts_ble
    have hsd : 0 < (sc.sWit.den : ℝ) := sc.sWit.den_pos_of_valid hs_val
    have htd : 0 < (sc.tWit.den : ℝ) := sc.tWit.den_pos_of_valid ht_val
    dsimp [sSubTURat, URat.toReal]
    change ((sc.sWit.num * sc.tWit.den - sc.tWit.num * sc.sWit.den : Nat) : ℝ) /
      ((sc.sWit.den * sc.tWit.den : Nat) : ℝ) = _
    rw [Nat.cast_sub hnat]; push_cast; field_simp [hsd.ne', htd.ne']
  have hsSubT_mem : (DInterval.ofURat sSubTURat).mem (sc.sWit.toReal - sc.tWit.toReal) :=
    hsSubT_eq ▸ DInterval.mem_ofURat hsSubT_val
  have h1_mem : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h2pos : 1 ≤ 2 := by decide
  have hmHi_mem : (DInterval.divNat (DInterval.ofURat hHi) 2).mem (hHi.toReal / (2 : Nat)) :=
    DInterval.mem_divNat hhHiI h2pos
  have hapLo_mem :
      (DInterval.divNat (DInterval.add (DInterval.ofNat 1) (DInterval.ofURat sc.betaLo)) 2).mem
        ((1 + sc.betaLo.toReal) / (2 : Nat)) :=
    DInterval.mem_divNat (DInterval.mem_add h1_mem (DInterval.mem_ofURat hbLo_val)) h2pos
  have hamRaw_mem :
      (DInterval.divNat (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat sc.betaHi)) 2).mem
        ((1 - sc.betaHi.toReal) / (2 : Nat)) :=
    DInterval.mem_divNat (DInterval.mem_sub h1_mem hbetaHiI) h2pos
  have hamLo_mem :
      (⟨SInt.maxZero
          (DInterval.divNat (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat sc.betaHi)) 2).lo,
        SInt.maxZero
          (DInterval.divNat (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat sc.betaHi)) 2).hi⟩ :
        DInterval).mem (max 0 ((1 - sc.betaHi.toReal) / (2 : Nat))) := by
    dsimp [DInterval.mem]
    rw [SInt.toReal_maxZero, SInt.toReal_maxZero]
    exact ⟨max_le_max le_rfl hamRaw_mem.1, max_le_max le_rfl hamRaw_mem.2⟩
  have hbpHi_mem := DInterval.mem_sub hrI
    (DInterval.mem_divPos hmHi_posG (DInterval.mem_sq hamLo_mem) hmHi_mem)
  have hsI := DInterval.mem_ofURat hs_val
  have htI := DInterval.mem_ofURat ht_val
  have hhank_mem :=
    DInterval.mem_add
      (DInterval.mem_add
        (DInterval.mem_sub
          (DInterval.mem_sub (DInterval.mem_mul hrRadI hrI)
            (DInterval.mem_mulNat 2
              (DInterval.mem_mul htI (DInterval.mem_sub hrRadI hrI))))
          (DInterval.mem_mulNat 2
            (DInterval.mem_mul hsSubT_mem
              (DInterval.mem_sub (DInterval.mem_mul hrRadI hapLo_mem) hbpHi_mem))))
        (DInterval.mem_mul (DInterval.mem_sq hsI)
          (DInterval.mem_sub (DInterval.mem_mul hrRadI hmHi_mem) hapLo_mem)))
      (DInterval.mem_mul (DInterval.mem_sq htI)
        (DInterval.mem_sub (DInterval.mem_mul hrRadI hmHi_mem) hamLo_mem))
  refine ⟨_, ?_, hhank_mem⟩
  refine hlin.trans (le_of_eq ?_)
  push_cast
  ring

private theorem subcellM4Hi_ge {rhoHi R hHi : URat} {sc : SupportSubcellSpec}
    (hrHi_val : rhoHi.valid = true) (hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true)
    (hR_val : R.valid = true) (hhHi_val : hHi.valid = true)
    (hbLo_val : sc.betaLo.valid = true) (hbHi_val : sc.betaHi.valid = true)
    (hs_val : sc.sWit.valid = true) (ht_val : sc.tWit.valid = true)
    (hts_ble : URat.leVal sc.tWit sc.sWit = true)
    (hmHi_posG : (DInterval.divNat (DInterval.ofURat hHi) 2).posGuard = true)
    (hrHalf_posG : (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)).posGuard = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hr : thirdAbsoluteMoment P ≤ rhoHi.toReal)
    (hh_hi : absFirstMoment P ≤ hHi.toReal)
    (hbeta : |signedSecondMoment P| ∈ Set.Icc sc.betaLo.toReal sc.betaHi.toReal) :
    fourthMoment P ≤ (subcellM4Hi rhoHi R hHi sc).toReal := by
  have hrI := DInterval.mem_ofURat hrHi_val
  have hrRadI := DInterval.mem_ofURat hR_val
  have hrSub1_eq := rSub1_toReal_eq hrHi_val hrHi1
  have hrSub1I : (DInterval.ofURat ⟨Nat.sub rhoHi.num rhoHi.den, rhoHi.den⟩).mem
      (rhoHi.toReal - 1) := hrSub1_eq ▸ DInterval.mem_ofURat hrHi_val
  obtain ⟨hm4_c, hm4_r⟩ := hP.fourthMoment_le_radial_of_rho_le hsupp hr
  have hc_mem : (subcellM4CoarseI rhoHi R).mem (R.toReal * rhoHi.toReal) :=
    DInterval.mem_mul hrRadI hrI
  have hr_mem : (subcellM4RadI rhoHi R).mem
      (1 + (R.toReal + 1) ^ 2 / (R.toReal + 1 / 2) * (rhoHi.toReal - 1)) := by
    unfold subcellM4RadI
    have hhalfI : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      simpa [URat.toReal] using hm
    exact DInterval.mem_add (by simpa using DInterval.mem_ofNat 1)
      (DInterval.mem_mul
        (DInterval.mem_divPos hrHalf_posG
          (DInterval.mem_sq (DInterval.mem_add hrRadI (by simpa using DInterval.mem_ofNat 1)))
          (DInterval.mem_add hrRadI hhalfI))
        hrSub1I)
  obtain ⟨vH, hm4_h, hh_mem⟩ :=
    subcellM4HankelI_mem hrHi_val hR_val hhHi_val hbLo_val hbHi_val hs_val ht_val hts_ble
      hmHi_posG hP hsupp hr hh_hi hbeta
  unfold subcellM4Hi
  exact m4_combine_hi hm4_c hc_mem hm4_r hr_mem hm4_h hh_mem

private theorem pt_mem_of_eq {s : SInt} {p : DInterval} (h : (⟨s, s⟩ : DInterval) = p) :
    p.mem s.toReal := by
  cases h
  exact ⟨le_rfl, le_rfl⟩

private theorem finishSubcellBounds
    {rhoLo rhoHi : URat} {zLo jsqHi dHi m4Hi : SInt} {y0I dPt m4Pt jsqPt y0Pt : DInterval}
    (hy0_chk : DInterval.sqrtChecked ⟨jsqHi, jsqHi⟩ = some y0I)
    (hdPt_eq : (⟨dHi, dHi⟩ : DInterval) = dPt)
    (hm4Pt_eq : (⟨m4Hi, m4Hi⟩ : DInterval) = m4Pt)
    (hjsqPt_eq : (⟨jsqHi, jsqHi⟩ : DInterval) = jsqPt)
    (hy0Pt_eq : (⟨y0I.hi, y0I.hi⟩ : DInterval) = y0Pt)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hz_nn : 0 ≤ zLo.toReal) (hz_le_r : zLo.toReal ≤ rhoHi.toReal)
    (hz_surr : zLo.toReal ≤ surrogateZeta P)
    (hjsq_ge : prawitzCellJsquare rhoHi.toReal zLo.toReal ≤ jsqHi.toReal)
    (hdHi_pos : 0 < dHi.toReal)
    (hdHi_ge : thirdAbsoluteMoment P + surrogateEta P ≤ dHi.toReal)
    (hm4_ge : fourthMoment P ≤ m4Hi.toReal) :
    ∃ dVal m4Val jsqVal y0Val : ℝ,
      dPt.mem dVal ∧ 0 < dVal ∧
      m4Pt.mem m4Val ∧ jsqPt.mem jsqVal ∧
      y0Pt.mem y0Val ∧ 0 ≤ y0Val ∧
      thirdAbsoluteMoment P + surrogateEta P ≤ dVal ∧
      fourthMoment P ≤ m4Val ∧
      (∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) ∧
      (∀ u : ℝ, 0 ≤ u → |(marginalCharFun P u).im| ≤ u ^ 3 * y0Val) := by
  have hjsq_nn : 0 ≤ jsqHi.toReal :=
    (hP.prawitzCellJsquare_nonneg_of_mem hρ hz_nn hz_le_r).trans hjsq_ge
  have hy0_mem := DInterval.mem_sqrtChecked hy0_chk
    (⟨le_rfl, le_rfl⟩ : (⟨jsqHi, jsqHi⟩ : DInterval).mem jsqHi.toReal)
  have hy0_ge : Real.sqrt jsqHi.toReal ≤ y0I.hi.toReal := hy0_mem.2
  have hy0_nn : 0 ≤ y0I.hi.toReal := (Real.sqrt_nonneg _).trans hy0_ge
  have him_sq : ∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqHi.toReal * u ^ 6 := fun u =>
    (hP.im_marginalCharFun_sq_le_cellJsquare_of_zeta_le hρ.2 hz_nn hz_surr u).trans
      (mul_le_mul_of_nonneg_right hjsq_ge (by positivity))
  have him_abs : ∀ u : ℝ, 0 ≤ u → |(marginalCharFun P u).im| ≤ u ^ 3 * y0I.hi.toReal := by
    intro u hu
    have h1 := Real.sqrt_le_sqrt (him_sq u)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hjsq_nn,
      show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hu 3), mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hy0_ge (pow_nonneg hu 3))
  exact ⟨dHi.toReal, m4Hi.toReal, jsqHi.toReal, y0I.hi.toReal,
    pt_mem_of_eq hdPt_eq, hdHi_pos, pt_mem_of_eq hm4Pt_eq,
    pt_mem_of_eq hjsqPt_eq, pt_mem_of_eq hy0Pt_eq,
    hy0_nn, hdHi_ge, hm4_ge, him_sq, him_abs⟩

private theorem finishSubcellPts_some {dHi m4Hi jsqHi : SInt}
    {opt : Option DInterval} {dPt m4Pt jsqPt y0Pt : DInterval}
    (h : finishSubcellPts dHi m4Hi jsqHi opt = some (dPt, m4Pt, jsqPt, y0Pt)) :
    ∃ y0I, opt = some y0I ∧
      (⟨dHi, dHi⟩ : DInterval) = dPt ∧
      (⟨m4Hi, m4Hi⟩ : DInterval) = m4Pt ∧
      (⟨jsqHi, jsqHi⟩ : DInterval) = jsqPt ∧
      (⟨y0I.hi, y0I.hi⟩ : DInterval) = y0Pt := by
  cases opt with
  | none => cases h
  | some y0I =>
    obtain ⟨h1, h2, h3, h4⟩ := letForce4_some h
    exact ⟨y0I, rfl, h1, h2, h3, h4⟩

private theorem computeSubcellBounds_sound
    {rhoLo rhoHi R bRhoHiLo : URat} {dStripHi : SInt} {hLo hHi : URat}
    {sc : SupportSubcellSpec} {dPt m4Pt jsqPt y0Pt : DInterval}
    (h : computeSubcellBounds rhoLo rhoHi R bRhoHiLo dStripHi hLo hHi sc =
      some (dPt, m4Pt, jsqPt, y0Pt))
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hdStrip : thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi.toReal)
    (hh : absFirstMoment P ∈ Set.Icc hLo.toReal hHi.toReal)
    (hbeta : |signedSecondMoment P| ∈ Set.Icc sc.betaLo.toReal sc.betaHi.toReal) :
    ∃ dVal m4Val jsqVal y0Val : ℝ,
      dPt.mem dVal ∧ 0 < dVal ∧
      m4Pt.mem m4Val ∧ jsqPt.mem jsqVal ∧
      y0Pt.mem y0Val ∧ 0 ≤ y0Val ∧
      thirdAbsoluteMoment P + surrogateEta P ≤ dVal ∧
      fourthMoment P ≤ m4Val ∧
      (∀ u : ℝ, (marginalCharFun P u).im ^ 2 ≤ jsqVal * u ^ 6) ∧
      (∀ u : ℝ, 0 ≤ u → |(marginalCharFun P u).im| ≤ u ^ 3 * y0Val) := by
  unfold computeSubcellBounds at h
  obtain ⟨hg, h⟩ := opt_ite_bind_some h
  simp only [Bool.and_eq_true, and_assoc] at hg
  rcases hg with
    ⟨hrLo_val, hrHi_val, hR_pos, hb_val, hrLo1, hrLoHi, hb_quad,
      hhLo_pos, hhHi_val, _, _, hbLo_val, hbHi_val, _, hbHi_le1,
      hs_val, ht_val, hts_ble, hhHi_posG, hR_posG, hmHi_posG, hrHalf_posG⟩
  obtain ⟨y0I, hy0_chk, hdPt_eq, hm4Pt_eq, hjsqPt_eq, hy0Pt_eq⟩ := finishSubcellPts_some h
  have hhLo_val : hLo.valid = true := hLo.valid_of_pos hhLo_pos
  have hR_val : R.valid = true := R.valid_of_pos hR_pos
  have hrHi1 : URat.leVal ⟨1, 1⟩ rhoHi = true := leVal_one_trans hrLo_val hrLo1 hrLoHi
  obtain ⟨hz_nn, hz_le_r, hz_surr⟩ :=
    subcellZLo_bounds hrHi_val hb_val hb_quad hhLo_val hhHi_val hbHi_val hbHi_le1
      hhHi_posG hP hρ.2 hh hbeta.2
  obtain ⟨hdHi_pos, hdHi_ge⟩ :=
    subcellDHi_bounds hrLo_val hrHi_val hR_val hhLo_val hhHi_val hR_posG hP hz_nn hz_surr
      hsupp hρ hdStrip hh
  exact finishSubcellBounds hy0_chk hdPt_eq hm4Pt_eq hjsqPt_eq hy0Pt_eq hP hρ
    hz_nn hz_le_r hz_surr
    (subcellJsqHi_ge hrHi_val hrHi1 hz_nn hz_le_r)
    hdHi_pos hdHi_ge
    (subcellM4Hi_ge hrHi_val hrHi1 hR_val hhHi_val hbLo_val hbHi_val hs_val ht_val hts_ble
      hmHi_posG hrHalf_posG hP hsupp hρ.2 hh.2 hbeta)

private theorem sq_lt_of_scoreSqLt {n : Nat} {totalHi : SInt} {rhoLo target : URat}
    (h : checkScoreSqLt n totalHi rhoLo target = true) :
    (n : ℝ) * (SInt.maxZero totalHi).toReal ^ 2 <
      (target.toReal * rhoLo.toReal) ^ 2 := by
  unfold checkScoreSqLt at h
  cases hg : rhoLo.pos && target.pos with
  | false => rw [hg] at h; cases h
  | true =>
    rw [hg] at h; simp only [↓reduceIte] at h
    rw [Bool.and_eq_true] at hg
    have hlt_nat := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
    have hcast :
        ((n * (((SInt.maxZero totalHi).mag * (SInt.maxZero totalHi).mag) *
            ((target.den * target.den) * (rhoLo.den * rhoLo.den))) : Nat) : ℝ) <
          ((((target.num * target.num) * (rhoLo.num * rhoLo.num)) *
            (prawitzGridScale * prawitzGridScale) : Nat) : ℝ) := by
      exact_mod_cast hlt_nat
    push_cast at hcast
    have ht_d : 0 < (target.den : ℝ) := target.den_pos_of_valid (target.valid_of_pos hg.2)
    have hr_d : 0 < (rhoLo.den : ℝ) := rhoLo.den_pos_of_valid (rhoLo.valid_of_pos hg.1)
    have hG : 0 < (prawitzGridScale : ℝ) := prawitzGridScale_pos
    have hmax_eq : (SInt.maxZero totalHi).toReal =
        ((SInt.maxZero totalHi).mag : ℝ) / (prawitzGridScale : ℝ) := by
      cases totalHi with
      | mk neg mag => cases neg <;> simp [SInt.maxZero, SInt.toReal, SInt.toInt, SInt.zero]
    rw [hmax_eq]; unfold URat.toReal
    have hlhs :
        (n : ℝ) * ((SInt.maxZero totalHi).mag : ℝ) ^ 2 / (prawitzGridScale : ℝ) ^ 2 =
          (n : ℝ) * (((SInt.maxZero totalHi).mag : ℝ) / (prawitzGridScale : ℝ)) ^ 2 := by ring
    have hrhs :
        ((target.num : ℝ) * (rhoLo.num : ℝ)) ^ 2 /
            ((target.den : ℝ) * (rhoLo.den : ℝ)) ^ 2 =
          ((target.num : ℝ) / (target.den : ℝ) * ((rhoLo.num : ℝ) / (rhoLo.den : ℝ))) ^ 2 := by
      ring
    rw [← hlhs, ← hrhs, div_lt_div_iff₀ (sq_pos_of_pos hG)
      (by positivity : (0 : ℝ) < ((target.den : ℝ) * (rhoLo.den : ℝ)) ^ 2)]
    linarith

private theorem exists_of_checkSupportTotalsForNs
    {rhoLo rhoHi c tau eps target : URat} {endN endH : SInt}
    {ns : List Nat} {lowTotals : List (SInt × SInt)} {highTotals : List SInt}
    {P1 : Nat → SInt × SInt → Prop} {P2 : Nat → SInt → Prop}
    (hlow : List.Forall₂ P1 ns lowTotals)
    (hhigh : List.Forall₂ P2 ns highTotals)
    (hchk : checkSupportTotalsForNs rhoLo rhoHi c tau eps target endN endH
      ns lowTotals highTotals = true)
    {n : Nat} (hn : n ∈ ns) :
    ∃ lowPair highSum,
      P1 n lowPair ∧ P2 n highSum ∧
      (match endpointLUpperChecked n rhoHi c eps,
          sharpenedTail4UpperChecked n c tau with
      | some endL, some tailHi =>
          let baseS :=
            SInt.add
              (SInt.add
                (SInt.add
                  (SInt.add (SInt.add lowPair.1 endL) lowPair.2)
                  endN)
                highSum)
              endH
          (SInt.add baseS tailHi).letForce fun totalHi =>
            checkScoreSqLt n totalHi rhoLo target
      | _, _ => false) = true := by
  induction ns generalizing lowTotals highTotals with
  | nil => nomatch hn
  | cons m ns' ih =>
    cases hlow with
    | cons hmLow hlowRest =>
      cases hhigh with
      | cons hmHigh hhighRest =>
        unfold checkSupportTotalsForNs at hchk
        rw [Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact ⟨_, _, hmLow, hmHigh, hchk.1⟩
        · exact ih hlowRest hhighRest hchk.2 hmem

/-- **Subcell score soundness (`checkSupportSubcellSpec`):**
for any `StandardizedLaw P` with `∀ᵐ x ∂P, |x| ≤ R.toReal`,
`thirdAbsoluteMoment P ∈ [rhoLo, rhoHi]`, `thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi`,
`absFirstMoment P ∈ [hLo, hHi]`, and `|signedSecondMoment P| ∈ [sc.betaLo, sc.betaHi]`,
`checkSupportSubcellSpec ... = true` entails `normalizedScore P n < target.toReal` for all `n ∈ ns`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportSubcellSpec
    {ns : List Nat} {rhoLo rhoHi R bRhoHiLo eps target : URat}
    {dStripHi : SInt} {hLo hHi : URat} {sc : SupportSubcellSpec}
    (hvalid : checkSupportSubcellSpec ns rhoLo rhoHi R bRhoHiLo eps target
      dStripHi hLo hHi sc = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hdStrip : thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi.toReal)
    (hh : absFirstMoment P ∈ Set.Icc hLo.toReal hHi.toReal)
    (hbeta : |signedSecondMoment P| ∈ Set.Icc sc.betaLo.toReal sc.betaHi.toReal) :
    normalizedScore P n < target.toReal := by
  unfold checkSupportSubcellSpec at hvalid
  simp only [Bool.and_eq_true, and_assoc] at hvalid
  rcases hvalid with
    ⟨_, hns_pos, hrLo_pos, _, _, _, heps_pos, htgt_pos, heps_lt1,
      _, _, _, hc_pos, htau_pos, htau_lt1, heps_tau, _, _, htau_ose, hmatch⟩
  have hn_ble := (allBoolList_iff_forall _ ns).mp hns_pos n hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hn_ble)
  have hrLo_pos_r : 0 < rhoLo.toReal := rhoLo.toReal_pos_of_pos hrLo_pos
  have htgt_pos_r : 0 < target.toReal := target.toReal_pos_of_pos htgt_pos
  have hc_pos_r : 0 < sc.c.toReal := sc.c.toReal_pos_of_pos hc_pos
  have htau_pos_r : 0 < sc.tau.toReal := sc.tau.toReal_pos_of_pos htau_pos
  have heps_val : eps.valid = true := eps.valid_of_pos heps_pos
  have htau_val : sc.tau.valid = true := sc.tau.valid_of_pos htau_pos
  have htau_lt1_r : sc.tau.toReal < 1 := by
    simpa [URat.toReal] using sc.tau.toReal_lt_of_ltVal htau_val (by decide) htau_lt1
  have htau_Ioc : sc.tau.toReal ∈ Set.Ioc 0 1 := ⟨htau_pos_r, htau_lt1_r.le⟩
  have heps_nn : 0 ≤ eps.toReal := eps.toReal_nonneg
  have heps_le_tau : eps.toReal ≤ sc.tau.toReal :=
    URat.toReal_le_of_leVal heps_val htau_val heps_tau
  let oneSubEps : URat := ⟨Nat.sub eps.den eps.num, eps.den⟩
  have hose_eq : oneSubEps.toReal = 1 - eps.toReal := by
    have hlt_n : eps.num < eps.den := by
      unfold URat.ltVal at heps_lt1
      have h : eps.num * 1 + 1 ≤ 1 * eps.den := Nat.le_of_ble_eq_true heps_lt1
      omega
    have hed : 0 < (eps.den : ℝ) := eps.den_pos_of_valid heps_val
    dsimp [oneSubEps, URat.toReal]
    change ((eps.den - eps.num : Nat) : ℝ) / (eps.den : ℝ) = _
    rw [Nat.cast_sub hlt_n.le]; field_simp [hed.ne']
  have htau_le_ose : sc.tau.toReal ≤ 1 - eps.toReal :=
    hose_eq ▸ URat.toReal_le_of_leVal htau_val heps_val htau_ose
  unopt_bool bdsTuple : hbds ← computeSubcellBounds rhoLo rhoHi R bRhoHiLo dStripHi hLo hHi sc in hmatch
  rcases bdsTuple with ⟨dPt, m4Pt, jsqPt, y0Pt⟩
  unopt_bool a0I : ha0 ← DInterval.profileA0Checked in hmatch
  unopt_bool endN : hendN ← endpointNUpperChecked eps in hmatch
  unopt_bool endH : hendH ← endpointHUpperChecked eps in hmatch
  cases hlow : checkSupportLowPanels ns rhoLo rhoHi R sc.c eps sc.tau
      dPt m4Pt jsqPt y0Pt a0I sc.lowPanels with
  | none => rw [hlow] at hmatch; cases hmatch
  | some lowTotals =>
    rw [hlow] at hmatch
    dsimp (config := { zeta := false }) only at hmatch
    cases hhigh : checkSupportHighPanels ns rhoLo rhoHi R sc.c sc.tau oneSubEps
        dPt m4Pt jsqPt a0I sc.highPanels with
    | none => rw [hhigh] at hmatch; cases hmatch
    | some highTotals =>
      rw [hhigh] at hmatch
      dsimp (config := { zeta := false }) only at hmatch
      obtain ⟨dVal, m4Val, jsqVal, y0Val, hd, hd_pos, hm4, hjsq, hy0, hy0_nn,
        hd_le, hm4_le, him_sq, him_abs⟩ :=
        computeSubcellBounds_sound hbds hP hsupp hρ hdStrip hh hbeta
      obtain ⟨ha0_mem, _, _⟩ := DInterval.mem_profileA0Checked ha0
      obtain ⟨hendN_le, hpi_eps⟩ := le_of_endpointNUpperChecked hendN
      obtain ⟨hendH_le, _⟩ := le_of_endpointHUpperChecked hendH
      have hlow_f2 := checkSupportLowPanels_sound hd hd_pos hm4 hjsq hy0 hy0_nn ha0_mem hlow
        hP hc_pos_r hsupp hρ hd_le hm4_le him_sq him_abs
      have hhigh_f2 := checkSupportHighPanels_sound hd hd_pos hm4 hjsq ha0_mem hhigh
        hP hsupp hρ hd_le hm4_le him_sq
      rw [hose_eq] at hhigh_f2
      obtain ⟨lowPair, highSum, hmLow, hmHigh, hcur⟩ :=
        exists_of_checkSupportTotalsForNs hlow_f2 hhigh_f2 hmatch hn
      cases hendL : endpointLUpperChecked n rhoHi sc.c eps with
      | none => rw [hendL] at hcur; cases hcur
      | some endL =>
        cases htail : sharpenedTail4UpperChecked n sc.c sc.tau with
        | none => rw [hendL, htail] at hcur; cases hcur
        | some tailHi =>
          rw [hendL, htail] at hcur
          dsimp (config := { proj := false }) only at hcur
          rw [SInt.letForce_eq] at hcur
          obtain ⟨hendL_le, _⟩ := le_of_endpointLUpperChecked hendL
          have htail_le := le_of_sharpenedTail4UpperChecked htail
          let baseS :=
            SInt.add
              (SInt.add
                (SInt.add
                  (SInt.add (SInt.add lowPair.1 endL) lowPair.2)
                  endN)
                highSum)
              endH
          let totalHi := SInt.add baseS tailHi
          have htot_le :
              prawitzEndpointSplitBound P n rhoHi.toReal sc.c.toReal
                sc.tau.toReal eps.toReal eps.toReal ≤
                (SInt.maxZero totalHi).toReal := by
            have h1 :
                prawitzEndpointSplitBound P n rhoHi.toReal sc.c.toReal
                  sc.tau.toReal eps.toReal eps.toReal ≤ totalHi.toReal := by
              unfold prawitzEndpointSplitBound
              dsimp only [totalHi, baseS]
              repeat rw [SInt.toReal_add]
              linarith [hmLow.1, hmLow.2, hmHigh, hendL_le, hendN_le, hendH_le, htail_le]
            rw [SInt.toReal_maxZero]
            exact h1.trans (le_max_right 0 _)
          exact hP.normalizedScore_lt_of_endpointSplit_sq_lt
            hn_pos hrLo_pos_r hρ.1 hρ.2 hc_pos_r htau_Ioc
            heps_nn heps_le_tau hpi_eps heps_nn htau_le_ose hpi_eps
            htot_le htgt_pos_r (sq_lt_of_scoreSqLt hcur)

/-- **`h`-group score soundness (`checkSupportHGroupSpec`):**
covers all `|signedSecondMoment P|` automatically on `absFirstMoment P ∈ [grp.hLo, grp.hHi]`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportHGroupSpec
    {ns : List Nat} {rhoLo rhoHi R bRhoHiLo eps target : URat}
    {dStripHi : SInt} {grp : SupportHGroupSpec}
    (hvalid : checkSupportHGroupSpec ns rhoLo rhoHi R bRhoHiLo eps target dStripHi grp = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc rhoLo.toReal rhoHi.toReal)
    (hdStrip : thirdAbsoluteMoment P + surrogateEta P ≤ dStripHi.toReal)
    (hh : absFirstMoment P ∈ Set.Icc grp.hLo.toReal grp.hHi.toReal) :
    normalizedScore P n < target.toReal := by
  unfold checkSupportHGroupSpec checkSupportHGroupHeader at hvalid
  rw [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨hhead, hscs⟩
  simp only [Bool.and_eq_true, and_assoc] at hhead
  rcases hhead with ⟨hrHi_val, hhLo_pos, hhHi_val, _, _, hmatch⟩
  cases hsub : grp.subcells with
  | nil => rw [hsub] at hmatch; cases hmatch
  | cons scHead scTail =>
    rw [hsub] at hmatch
    dsimp only at hmatch
    simp only [Bool.and_eq_true, and_assoc] at hmatch
    rcases hmatch with ⟨hbEnd_val, _, hfeas, hcov⟩
    let betaEnd := ((scHead :: scTail).getLast (List.cons_ne_nil scHead scTail)).betaHi
    have hbeta_le : |signedSecondMoment P| ≤ betaEnd.toReal := by
      have hsq_min := hP.sq_signedSecondMoment_le_min hρ.2 grp.hLo.toReal_nonneg hh
      rw [sq_abs] at hsq_min
      have hhLo_val : grp.hLo.valid = true := grp.hLo.valid_of_pos hhLo_pos
      have hhLo_d : 0 < (grp.hLo.den : ℝ) := grp.hLo.den_pos_of_valid hhLo_val
      have hhHi_d : 0 < (grp.hHi.den : ℝ) := grp.hHi.den_pos_of_valid hhHi_val
      have hrHi_d : 0 < (rhoHi.den : ℝ) := rhoHi.den_pos_of_valid hrHi_val
      have hb_d : 0 < (betaEnd.den : ℝ) := betaEnd.den_pos_of_valid hbEnd_val
      unfold checkBetaEndFeasible at hfeas
      rw [Bool.or_eq_true] at hfeas
      have hsq_le : signedSecondMoment P ^ 2 ≤ betaEnd.toReal ^ 2 := by
        rcases hfeas with hcOk | hmOk
        · have hnat := Nat.le_of_ble_eq_true hcOk
          have hreal :
              ((grp.hLo.den : ℝ) * (grp.hLo.den : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ)) ≤
                ((grp.hLo.num : ℝ) * (grp.hLo.num : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ)) +
                  ((betaEnd.num : ℝ) * (betaEnd.num : ℝ)) * ((grp.hLo.den : ℝ) * (grp.hLo.den : ℝ)) := by
            exact_mod_cast hnat
          have h1 : 1 ≤ grp.hLo.toReal ^ 2 + betaEnd.toReal ^ 2 := by
            unfold URat.toReal
            rw [div_pow, div_pow]
            have hden : 0 < (grp.hLo.den : ℝ) ^ 2 * (betaEnd.den : ℝ) ^ 2 := by positivity
            have hrew :
                (grp.hLo.num : ℝ) ^ 2 / (grp.hLo.den : ℝ) ^ 2 +
                    (betaEnd.num : ℝ) ^ 2 / (betaEnd.den : ℝ) ^ 2 - 1 =
                  (((grp.hLo.num : ℝ) * (grp.hLo.num : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ)) +
                    ((betaEnd.num : ℝ) * (betaEnd.num : ℝ)) * ((grp.hLo.den : ℝ) * (grp.hLo.den : ℝ)) -
                    ((grp.hLo.den : ℝ) * (grp.hLo.den : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ))) /
                  ((grp.hLo.den : ℝ) ^ 2 * (betaEnd.den : ℝ) ^ 2) := by
              field_simp [hhLo_d.ne', hb_d.ne']
            exact sub_nonneg.mp (hrew ▸ div_nonneg (by linarith) hden.le)
          have hh_sq : grp.hLo.toReal ^ 2 ≤ absFirstMoment P ^ 2 :=
            pow_le_pow_left₀ grp.hLo.toReal_nonneg hh.1 2
          linarith [hsq_min.trans (min_le_left _ _)]
        · have hnat := Nat.le_of_ble_eq_true hmOk
          have hreal :
              ((rhoHi.num : ℝ) * (grp.hHi.num : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ)) ≤
                ((rhoHi.den : ℝ) * (grp.hHi.den : ℝ)) *
                  ((betaEnd.den : ℝ) * (betaEnd.den : ℝ) + (betaEnd.num : ℝ) * (betaEnd.num : ℝ)) := by
            exact_mod_cast hnat
          have h1 : rhoHi.toReal * grp.hHi.toReal ≤ 1 + betaEnd.toReal ^ 2 := by
            unfold URat.toReal
            rw [div_pow]
            have hden : 0 < (rhoHi.den : ℝ) * (grp.hHi.den : ℝ) * (betaEnd.den : ℝ) ^ 2 := by positivity
            have hrew :
                1 + (betaEnd.num : ℝ) ^ 2 / (betaEnd.den : ℝ) ^ 2 -
                    ((rhoHi.num : ℝ) / (rhoHi.den : ℝ)) * ((grp.hHi.num : ℝ) / (grp.hHi.den : ℝ)) =
                  (((rhoHi.den : ℝ) * (grp.hHi.den : ℝ)) *
                    ((betaEnd.den : ℝ) * (betaEnd.den : ℝ) + (betaEnd.num : ℝ) * (betaEnd.num : ℝ)) -
                    ((rhoHi.num : ℝ) * (grp.hHi.num : ℝ)) * ((betaEnd.den : ℝ) * (betaEnd.den : ℝ))) /
                  ((rhoHi.den : ℝ) * (grp.hHi.den : ℝ) * (betaEnd.den : ℝ) ^ 2) := by
              field_simp [hrHi_d.ne', hhHi_d.ne', hb_d.ne']
            exact sub_nonneg.mp (hrew ▸ div_nonneg (by linarith) hden.le)
          have hprod : thirdAbsoluteMoment P * absFirstMoment P ≤ rhoHi.toReal * grp.hHi.toReal :=
            mul_le_mul hρ.2 hh.2 hP.absFirstMoment_pos.le
              (hP.thirdAbsoluteMoment_pos.le.trans hρ.2)
          linarith [hsq_min.trans (min_le_right _ _)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq betaEnd.toReal_nonneg]
      exact Real.sqrt_le_sqrt hsq_le
    have hbeta_Icc : |signedSecondMoment P| ∈ Set.Icc (⟨0, 1⟩ : URat).toReal betaEnd.toReal := by
      refine ⟨?_, hbeta_le⟩
      have h0 : (⟨0, 1⟩ : URat).toReal = 0 := by unfold URat.toReal; norm_num
      rw [h0]; exact abs_nonneg _
    obtain ⟨sc, hsc_mem, _, _, hbeta_sc⟩ :=
      mem_some_of_checkContiguousURatCover
        SupportSubcellSpec.betaLo SupportSubcellSpec.betaHi
        (by decide) hbEnd_val hcov hbeta_Icc
    rw [← hsub] at hsc_mem
    have hsc_ok := (allBoolList_iff_forall _ grp.subcells).mp hscs sc hsc_mem
    exact hP.normalizedScore_lt_of_checkSupportSubcellSpec hsc_ok hn hsupp hρ hdStrip hh hbeta_sc

/-- **Bounded-support `ρ`-strip score soundness (`checkSupportStripSpec`):**
for any `StandardizedLaw P` with `∀ᵐ x ∂P, |x| ≤ strip.R.toReal` and
`thirdAbsoluteMoment P ∈ [strip.rhoLo, strip.rhoHi]`, `checkSupportStripSpec ns eps target strip = true`
entails `normalizedScore P n < target.toReal` for every `n ∈ ns` (retaining arbitrary `P {0} ≥ 0`). -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportStripSpec
    {ns : List Nat} {eps target : URat} {strip : SupportStripSpec}
    (hvalid : checkSupportStripSpec ns eps target strip = true)
    {n : ℕ} (hn : n ∈ ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ strip.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal) :
    normalizedScore P n < target.toReal := by
  unfold checkSupportStripSpec at hvalid
  rw [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨hhead, hbody⟩
  cases hd : computeStripDBaseHi strip.rhoLo strip.rhoHi strip.R
      strip.bRhoHiHi strip.bRhoLoHi strip.sRhoLo with
  | none => rw [hd] at hbody; cases hbody
  | some dStripHi =>
    rw [hd] at hbody
    dsimp only at hbody
    have hdStrip := computeStripDBaseHi_sound hd hP hsupp hρ
    unfold checkSupportStripHeader at hhead
    simp only [Bool.and_eq_true, and_assoc] at hhead
    rcases hhead with ⟨_, _, _, _, _, _, hrHi_val, _, _, _, _, _, hmatch⟩
    rw [hd] at hmatch
    cases hgrps : strip.hGroups with
    | nil => rw [hgrps] at hmatch; cases hmatch
    | cons gHead gTail =>
      rw [hgrps] at hmatch
      dsimp only at hmatch
      simp only [Bool.and_eq_true, and_assoc] at hmatch
      rcases hmatch with ⟨hh0_pos, hh0_prod, hcov⟩
      have hh0_val : gHead.hLo.valid = true := gHead.hLo.valid_of_pos hh0_pos
      have hh0_le_inv : gHead.hLo.toReal ≤ 1 / strip.rhoHi.toReal := by
        have hnat := Nat.le_of_ble_eq_true hh0_prod
        have hreal : (gHead.hLo.num : ℝ) * (strip.rhoHi.num : ℝ) ≤
            (gHead.hLo.den : ℝ) * (strip.rhoHi.den : ℝ) := by exact_mod_cast hnat
        have hd1 : 0 < (gHead.hLo.den : ℝ) := gHead.hLo.den_pos_of_valid hh0_val
        have hd2 : 0 < (strip.rhoHi.den : ℝ) := strip.rhoHi.den_pos_of_valid hrHi_val
        have hrHi_pos : 0 < strip.rhoHi.toReal :=
          lt_of_lt_of_le zero_lt_one (hP.thirdAbsoluteMoment_ge_one.trans hρ.2)
        rw [le_div_iff₀ hrHi_pos]
        unfold URat.toReal
        have hrew :
            ((gHead.hLo.num : ℝ) / (gHead.hLo.den : ℝ)) *
                ((strip.rhoHi.num : ℝ) / (strip.rhoHi.den : ℝ)) =
              ((gHead.hLo.num : ℝ) * (strip.rhoHi.num : ℝ)) /
                ((gHead.hLo.den : ℝ) * (strip.rhoHi.den : ℝ)) := by ring
        rw [hrew, div_le_one (mul_pos hd1 hd2)]
        exact hreal
      have hh_mem_base := hP.absFirstMoment_mem_Icc_of_rho_le hρ.2 hh0_le_inv
      have hh_Icc : absFirstMoment P ∈ Set.Icc gHead.hLo.toReal (⟨1, 1⟩ : URat).toReal := by
        refine ⟨hh_mem_base.1, ?_⟩
        simpa [URat.toReal] using hh_mem_base.2
      obtain ⟨grp, hgrp_mem, _, _, hh_grp⟩ :=
        mem_some_of_checkContiguousURatCover
          SupportHGroupSpec.hLo SupportHGroupSpec.hHi
          hh0_val (by decide) hcov hh_Icc
      rw [← hgrps] at hgrp_mem
      have hgrp_ok := (allBoolList_iff_forall _ strip.hGroups).mp hbody grp hgrp_mem
      exact hP.normalizedScore_lt_of_checkSupportHGroupSpec hgrp_ok hn hsupp hρ hdStrip hh_grp

/-- **Bounded-support multi-strip cover score soundness (`checkSupportCoverSpec`):**
allows per-strip support radius `strip.R` so a single cover handles multi-row support
contractions (`n = 4`, `n = 5`, `n = 6..9`) and `ρ`-dependent upper-tail envelopes
(`R = 2 * strip.rhoHi + 5 / 2`). -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec
    {cover : SupportCoverSpec} (hvalid : checkSupportCoverSpec cover = true)
    {n : ℕ} (hn : n ∈ cover.ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal)
    (hsupp : ∀ strip ∈ cover.strips,
      thirdAbsoluteMoment P ∈ Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal →
      ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ strip.R.toReal) :
    normalizedScore P n < cover.target.toReal := by
  unfold checkSupportCoverSpec checkSupportCoverHeader at hvalid
  simp only [Bool.and_eq_true, and_assoc] at hvalid
  rcases hvalid with ⟨_, _, hstart_val, hend_val, _, _, _, _, hcov, hstrips⟩
  obtain ⟨strip, hstrip_mem, _, _, hρ_strip⟩ :=
    mem_some_of_checkContiguousURatCover
      SupportStripSpec.rhoLo SupportStripSpec.rhoHi
      hstart_val hend_val hcov hρ
  have hstrip_ok := (allBoolList_iff_forall _ cover.strips).mp hstrips strip hstrip_mem
  exact hP.normalizedScore_lt_of_checkSupportStripSpec hstrip_ok hn
    (hsupp strip hstrip_mem hρ_strip) hρ_strip

/-- Uniform-`R` specialization of `StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec`. -/
theorem StandardizedLaw.normalizedScore_lt_of_checkSupportCoverSpec_constR
    {cover : SupportCoverSpec} {R₀ : URat}
    (hvalid : checkSupportCoverSpec cover = true)
    (hR : allBoolList (fun s => s.R.valid && URat.leVal R₀ s.R) cover.strips = true)
    (hR₀ : R₀.valid = true)
    {n : ℕ} (hn : n ∈ cover.ns)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R₀.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc cover.rhoStart.toReal cover.rhoEnd.toReal) :
    normalizedScore P n < cover.target.toReal := by
  refine hP.normalizedScore_lt_of_checkSupportCoverSpec hvalid hn hρ ?_
  intro strip hstrip_mem _
  have hok := (allBoolList_iff_forall _ cover.strips).mp hR strip hstrip_mem
  rw [Bool.and_eq_true] at hok
  have hle := URat.toReal_le_of_leVal hR₀ hok.1 hok.2
  filter_upwards [hsupp] with x hx
  exact hx.trans hle

end

end BerryEsseen
